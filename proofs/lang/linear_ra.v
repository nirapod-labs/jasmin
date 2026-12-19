(* * Return-address integrity of linear programs *)

(* By [lra_run cond s sg], from [s] and while [cond] holds, the small-step run
   of a linear program respects the call/return discipline word for word:
   - A call, Lcall, pushes onto the shadow stack [sg] the word it writes,
     the encoding of the label that follows it.
   - A return, Lret or Ligoto, reads a word that is on top of [sg], and pops
     it.
   The run must reach a state where [cond] fails, and every step on the way
   succeeds.

   Its proof for linearized code goes through a ghost semantics: [gstep]
   runs the program on states that carry the shadow stack and a flag [gok],
   which a return clears when it reads a word other than the top.  Since the
   ghost never fails where the program does not, the ghost run of a
   terminating run ends with [gok] set exactly when the run respects the
   discipline, by [lra_of_gilsem].

   The linearization proof relates the mix-step form of the ghost semantics
   to the source, calls being events in [gmix_ilsteps].  [gbridge] relates the
   ghost and plain mix-step loops of a piece of code without returns. The
   ghost part stays constant, and at a call it is pushed into the event. *)

From ITree Require Import Basics ITree ITreeFacts Events.Exception Interp.Recursion Props.Leaf
  Basics.HeterogeneousRelations.
Import Basics.Monads.
From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq.
From Coq Require Import Utf8.
Require oseq.
Require Import while it_sems_core_defs it_sems_core psem fexpr_sem compiler_util label
  one_varmap linear linear_sem linear_facts it_sems_one_varmap mix_to_small_steps.
Require Import xrutt xrutt_facts rutt_extras core_logics.

Import Memory.

Set SsrOldRewriteGoalsOrder.

#[local] Existing Instance withsubword.
#[local] Existing Instance do_enforce_defined_variables.

Section RA.

Context
  {asm_op syscall_state : Type}
  {ep : EstateParams syscall_state}
  {spp : SemPexprParams}
  {sip : SemInstrParams asm_op syscall_state}
  {ovm_i : one_varmap_info}
  {vinfo : veneer_info}
  {lbll: label_layout}
  (P : lprog).

Notation labels := (label_in_lprog P).
Notation vrsp := (v_var (vid (lp_rsp P))).

(* ---------------------------------------------------------------------- *)
(* Call/return discipline                                                  *)

(* Word written by the call at [s], the encoding of the label after it, as
   in [eval_instr]. *)
Definition call_word (s : lstate) : option pointer :=
  if get_label_after_pc P s is Ok lbl then encode_label labels (lfn s, lbl) else None.

(* Word read by return [i] at [s], as in [eval_instr]. *)
Definition ret_word (i : linstr_r) (s : lstate) : option pointer :=
  match i with
  | Lret =>
      if (Let sp := get_var (lvm s) vrsp >>= to_pointer in read (lmem s) Aligned sp Uptr)
         is Ok w then Some w else None
  | Ligoto e =>
      if (sem_rexpr (lmem s) (lvm s) e >>= to_pointer) is Ok w then Some w else None
  | _ => None
  end.

Definition is_ret (i : linstr_r) : bool :=
  match i with
  | Lret | Ligoto _ => true
  | _ => false
  end.

(* One step of the shadow stack. *)
Definition lra_next (s : lstate) (sg sg1 : seq pointer) : Prop :=
  match find_instr P s with
  | Some i =>
    match li_i i with
    | Lcall _ _ => exists2 w, call_word s = Some w & sg1 = w :: sg
    | Lret | Ligoto _ => exists2 w, ret_word (li_i i) s = Some w & sg = w :: sg1
    | _ => sg1 = sg
    end
  | None => sg1 = sg
  end.

Inductive lra_run (cond : lstate -> bool) : lstate -> seq pointer -> Prop :=
| lra_end s sg : ~~ cond s -> lra_run s sg
| lra_step s sg s1 sg1 :
    cond s -> step P s = ok s1 -> lra_next s sg sg1 -> lra_run s1 sg1 -> lra_run s sg.

(* ---------------------------------------------------------------------- *)
(* Ghost semantics                                                         *)

Record gstate := GState { gls : lstate; gsg : seq pointer; gok : bool }.

Definition gnext (s : lstate) (sg : seq pointer) (okf : bool) : seq pointer * bool :=
  match find_instr P s with
  | Some i =>
    match li_i i with
    | Lcall _ _ => if call_word s is Some w then (w :: sg, okf) else (sg, false)
    | Lret | Ligoto _ =>
      match ret_word (li_i i) s, sg with
      | Some w, w0 :: sg' => (sg', okf && (w0 == w))
      | _, _ => (behead sg, false)
      end
    | _ => (sg, okf)
    end
  | None => (sg, okf)
  end.

Definition gstep (g : gstate) : exec gstate :=
  Let s1 := step P (gls g) in
  let: (sg1, ok1) := gnext (gls g) (gsg g) (gok g) in
  ok (GState s1 sg1 ok1).

Lemma gstepE g g1 :
  gstep g = ok g1 ->
  [/\ step P (gls g) = ok (gls g1) & gnext (gls g) (gsg g) (gok g) = (gsg g1, gok g1)].
Proof.
  rewrite /gstep; t_xrbindP => s1 -> /=.
  by case: gnext => sg1 ok1 [<-].
Qed.

Lemma gstep_ok g s1 :
  step P (gls g) = ok s1 ->
  gstep g = ok (GState s1 (gnext (gls g) (gsg g) (gok g)).1 (gnext (gls g) (gsg g) (gok g)).2).
Proof. by rewrite /gstep => -> /=; case: gnext. Qed.

Lemma gstep_err g e : step P (gls g) = Error e -> gstep g = Error e.
Proof. by rewrite /gstep => ->. Qed.

Lemma step_call_word s s1 i o d :
  find_instr P s = Some i -> li_i i = Lcall o d -> step P s = ok s1 ->
  exists w, call_word s = Some w.
Proof.
  rewrite /step /call_word => -> hi; rewrite /eval_instr hi.
  case: o {hi} => [r|]; t_xrbindP.
  + by move=> _ lbl -> w; rewrite /rencode_label => /o2rP hw *; exists w.
  by move=> _ sp v _ _ vm _ lbl -> w; rewrite /rencode_label => /o2rP hw *; exists w.
Qed.

Lemma step_ret_word s s1 i :
  find_instr P s = Some i -> is_ret (li_i i) -> step P s = ok s1 ->
  exists w, ret_word (li_i i) s = Some w.
Proof.
  rewrite /step => -> + ; rewrite /eval_instr.
  case: (li_i i) => //= [ | e] _.
  + t_xrbindP => sp v hv hsp w hw _ _ _.
    by rewrite hv /= hsp /= hw /=; exists w.
  t_xrbindP => w v hv hw _ _ _.
  by rewrite hv /= hw /=; exists w.
Qed.

Lemma gnext_plain s sg okf :
  (forall i, find_instr P s = Some i -> ~~ is_ret (li_i i)) ->
  is_call P s = None ->
  gnext s sg okf = (sg, okf).
Proof.
  rewrite /gnext /is_call.
  case: find_instr => [i | //] /(_ i erefl).
  by case: (li_i i).
Qed.

Lemma gnext_call s s1 f sg okf :
  is_call P s = Some f -> step P s = ok s1 ->
  exists2 w, call_word s = Some w & gnext s sg okf = (w :: sg, okf).
Proof.
  rewrite /gnext /is_call.
  case hi: find_instr => [i | //].
  case hl: (li_i i) => [ | | o d | | | | | | | ] // _ hstep.
  have [w hw] := step_call_word hi hl hstep.
  by rewrite hw; exists w.
Qed.

(* ---------------------------------------------------------------------- *)
(* Ghost runs and the discipline                                          *)

Section GPATH.

Context (cond : lstate -> bool).

Inductive gpath : gstate -> gstate -> Prop :=
| gpath0 g : gpath g g
| gpathS g g1 g2 : cond (gls g) -> gstep g = ok g1 -> gpath g1 g2 -> gpath g g2.

Lemma gpath_snoc g g1 g2 :
  gpath g g1 -> cond (gls g1) -> gstep g1 = ok g2 -> gpath g g2.
Proof.
  elim => [g0 | g0 g0' g0'' hc hs _ ih] hc1 hs1.
  + by apply: gpathS hc1 hs1 (gpath0 _).
  by apply: gpathS hc hs (ih hc1 hs1).
Qed.

Lemma gnext_ok s sg okf : (gnext s sg okf).2 -> okf.
Proof.
  rewrite /gnext; case: find_instr => [i | //].
  case: (li_i i) => // [o d | | e].
  + by case: call_word.
  + by case: ret_word => [w | ] //; case: sg => [ | ? ?] //= /andP [].
  by case: ret_word => [w | ] //; case: sg => [ | ? ?] //= /andP [].
Qed.

Lemma gpath_ok g g' : gpath g g' -> gok g' -> gok g.
Proof.
  elim => // g0 g1 g2 _ /gstepE [_ hn] _ ih /ih h1.
  by apply: (@gnext_ok (gls g0) (gsg g0) (gok g0)); rewrite hn /=.
Qed.

Lemma lra_of_gpath g g' :
  gpath g g' -> ~~ cond (gls g') -> gok g' -> lra_run cond (gls g) (gsg g).
Proof.
  elim => [g0 | g0 g1 g2 hc hs hp ih] hend hok.
  + exact: lra_end.
  have ok1 := gpath_ok hp hok.
  have [hstep hn] := gstepE hs.
  apply: (lra_step hc hstep _ (ih hend hok)).
  move: hn ok1; rewrite /gnext /lra_next.
  case: find_instr => [i | ]; last by move=> [<- _].
  case: (li_i i) => [? ? ? | ? | o d | | | ? ? | ? | e | ? ? | ? ?];
    [ by move=> [<- _] | by move=> [<- _] | | | by move=> [<- _] | by move=> [<- _]
    | by move=> [<- _] | | by move=> [<- _] | by move=> [<- _] ].
  + by case: call_word => [w | ] [<- <-] //; exists w.
  + case: ret_word => [w | ]; last by move=> [_ <-].
    by case: (gsg g0) => [ | w0 sg] [<- <-] // /andP [_ /eqP ->]; exists w.
  case: ret_word => [w | ]; last by move=> [_ <-].
  by case: (gsg g0) => [ | w0 sg] [<- <-] // /andP [_ /eqP ->]; exists w.
Qed.

End GPATH.

(* ---------------------------------------------------------------------- *)
(* Runs: extensionality, termination by fuel, plain stretches             *)

Lemma lra_run_ext (cond1 cond2 : lstate -> bool) s sg :
  cond1 =1 cond2 -> lra_run cond1 s sg -> lra_run cond2 s sg.
Proof.
  move=> he; elim => {s sg} [s sg hc | s sg s1 sg1 hc hs hn _ ih].
  + by apply: lra_end; rewrite -he.
  by apply: (lra_step _ hs hn ih); rewrite -he.
Qed.

Definition is_cr (i : linstr_r) : bool :=
  if i is Lcall _ _ then true else is_ret i.

Lemma lra_next_plain s sg sg1 :
  (forall i, find_instr P s = Some i -> ~~ is_cr (li_i i)) ->
  lra_next s sg sg1 -> sg1 = sg.
Proof.
  rewrite /lra_next; case: find_instr => [i | //] /(_ i erefl).
  by case: (li_i i).
Qed.

Lemma lra_next_plain' s sg :
  (forall i, find_instr P s = Some i -> ~~ is_cr (li_i i)) -> lra_next s sg sg.
Proof.
  rewrite /lra_next; case: find_instr => [i | //] /(_ i erefl).
  by case: (li_i i).
Qed.

Lemma step_find s s1 : step P s = ok s1 -> exists i, find_instr P s = Some i.
Proof. by rewrite /step; case: find_instr => [i | //] _; exists i. Qed.

Definition lterm_inv (cond : lstate -> bool) (s i : lstate) : Prop :=
  forall n r, lsem_body_n P cond n i = ok (inr r) -> exists m, lsem_body_n P cond m s = ok (inr r).

Definition lterm (cond : lstate -> bool) (s : lstate) : Prop :=
  exists n s', lsem_body_n P cond n s = ok (inr s').

Lemma lsem_body_n_ext (cond1 cond2 : lstate -> bool) n s :
  cond1 =1 cond2 -> lsem_body_n P cond1 n s = lsem_body_n P cond2 n s.
Proof.
  move=> he; elim: n s => //= n ih s; rewrite /lsem_body he.
  by case: ifP => // _; case: step => //= s1.
Qed.

Lemma lterm_ext (cond1 cond2 : lstate -> bool) s : cond1 =1 cond2 -> lterm cond1 s -> lterm cond2 s.
Proof. by move=> he [n [s' h]]; exists n, s'; rewrite -(lsem_body_n_ext n s he). Qed.

Lemma lterm_step cond s s1 : lterm cond s -> cond s -> step P s = ok s1 -> lterm cond s1.
Proof.
  move=> [[ | n] [s' /=]] // + hc hs; rewrite /lsem_body hc hs /= => h.
  by exists n, s'.
Qed.

Lemma lterm_ok cond s : lterm cond s -> cond s -> exists s1, step P s = ok s1.
Proof.
  move=> [[ | n] [s' /=]] // + hc; rewrite /lsem_body hc.
  by case: step => // s1 _; exists s1.
Qed.

Inductive nrun (cond : lstate -> bool) : lstate -> lstate -> Prop :=
| nrun0 s : nrun s s
| nrunS s s1 s2 :
    cond s -> step P s = ok s1 ->
    (forall i, find_instr P s = Some i -> ~~ is_cr (li_i i)) ->
    nrun s1 s2 -> nrun s s2.

Lemma lra_run_inv cond s sg :
  lra_run cond s sg -> cond s ->
  exists s1 sg1, [/\ step P s = ok s1, lra_next s sg sg1 & lra_run cond s1 sg1].
Proof.
  case => [s0 sg0 hc hc' | s0 sg0 s1 sg1 _ hs hn hr _]; first by rewrite hc' in hc.
  by exists s1, sg1.
Qed.

Lemma lra_run_nrun cond s s' sg : nrun cond s s' -> lra_run cond s sg -> lra_run cond s' sg.
Proof.
  elim => {s s'} // s s1 s2 hc hs hpl _ ih /lra_run_inv /(_ hc) [s1' [sg1 [hs' hn hr]]].
  move: hs'; rewrite hs => -[?]; subst s1'.
  by have ? := lra_next_plain hpl hn; subst sg1; apply: ih.
Qed.

(* A stretch of code, from [lo] to the end of the body of [fn], whose steps
   are plain and stay in it. *)
Lemma lra_run_tail cond fn lfd lo :
  get_fundef (lp_funcs P) fn = Some lfd ->
  (forall s, lfn s = fn -> cond s = (lpc s != size (lfd_body lfd))) ->
  (forall s s1, lfn s = fn -> lo <= lpc s < size (lfd_body lfd) -> step P s = ok s1 ->
     lfn s1 = fn /\ lo <= lpc s1 <= size (lfd_body lfd)) ->
  (forall k i, lo <= k -> oseq.onth (lfd_body lfd) k = Some i -> ~~ is_cr (li_i i)) ->
  forall s sg, lfn s = fn -> lo <= lpc s <= size (lfd_body lfd) -> lterm cond s ->
    lra_run cond s sg.
Proof.
  move=> hget hcond hreg hpl s sg hfn hb [n [s' hn]].
  elim: n s hfn hb hn => [ | n ih] s hfn /andP [hlo hhi] //=.
  rewrite /lsem_body hcond //.
  case: eqP => [heq _ | hne].
  + by apply: lra_end; rewrite hcond // heq eqxx.
  have hlt : lpc s < size (lfd_body lfd) by rewrite ltn_neqAle hhi andbT; apply/eqP.
  case hs: step => [s1 | //] /= hn.
  have [hfn1 hb1] := hreg _ _ hfn (introT andP (conj hlo hlt)) hs.
  have hpl' : forall i, find_instr P s = Some i -> ~~ is_cr (li_i i).
  + by move=> i; rewrite /find_instr hfn hget /=; apply: hpl.
  apply: (lra_step (sg1 := sg) _ hs (lra_next_plain' sg hpl') (ih _ hfn1 hb1 hn)).
  by rewrite hcond //; apply/eqP.
Qed.

Section MIX.

Context {E E0 : Type -> Type} {wE : with_Error E E0}.

Local Lemma LeafRet {R} {a b : R} : Leaf (E := E) b (Ret a) -> b = a.
Proof. exact: Leaf_Ret_inv. Qed.

Local Lemma LeafBind {R S} {t : itree E R} {k : R -> itree E S} {a} :
  Leaf a (ITree.bind t k) -> exists b, Leaf b t /\ Leaf a (k b).
Proof. exact: Leaf_bind_inv. Qed.

Local Lemma LeafVis {X Y} {e : E X} {k : X -> itree E Y} {b} :
  Leaf b (Vis e k) -> exists x, Leaf b (k x).
Proof. exact: Leaf_Vis_inv. Qed.

Notation gCallE := (CallE funname gstate).

Definition gistep (g : gstate) : itree E gstate := iresult (gstep g).
Definition gis_call (g : gstate) : option funname := is_call P (gls g).
Definition gcheck_call (g g' : gstate) : bool := check_call (gls g) (gls g').
Definition gfun_cond (fn : funname) (g : gstate) : bool := handle_call_cond P fn (gls g).

(* Ghost small-step semantics. *)
Definition gilsem (cond : gstate -> bool) (g : gstate) : itree E gstate :=
  while cond gistep g.

Lemma lra_of_gilsem (cond : lstate -> bool) g g' :
  Leaf g' (gilsem (fun g => cond (gls g)) g) -> gok g' -> lra_run cond (gls g) (gsg g).
Proof.
  move=> hL hok.
  have hinv := @Leaf_iter_inv _ _ _ (while_body (fun g => cond (gls g)) gistep) g
     (gpath cond g) (fun r => gpath cond g r /\ ~~ cond (gls r)).
  have [hp hend] : gpath cond g g' /\ ~~ cond (gls g'); last exact: lra_of_gpath hp hend hok.
  apply: (hinv _ (gpath0 _ _) g' hL).
  move=> i r hpi; rewrite /while_body.
  case: ifP => hc.
  + move=> /LeafBind [i' [hi' hr]].
    have -> := LeafRet hr.
    move: hi'; rewrite /gistep /iresult.
    case hs: gstep => [i'' | e] /=.
    * by move=> /LeafRet ->; apply: gpath_snoc hpi hc hs.
    by move=> /LeafVis [[]].
  by move=> /LeafRet ->; split => //; rewrite hc.
Qed.

Import MonadNotation.
Local Open Scope monad_scope.

Lemma lra_of_gilsem_ret (cond : lstate -> bool) g g' :
  gilsem (fun g => cond (gls g)) g ≈ Ret g' -> gok g' -> lra_run cond (gls g) (gsg g).
Proof. move=> h; apply: lra_of_gilsem; rewrite h; exact: Leaf_Ret. Qed.

Lemma iresult_eutt_ret {T} (r : exec T) a : iresult (E := E) r ≈ Ret a -> r = ok a.
Proof.
  move=> h; have : Leaf a (iresult (E := E) r) by rewrite h; exact: Leaf_Ret.
  clear h; case: r => [v | e] /=; first by move=> /LeafRet ->.
  by move=> /LeafVis [[]].
Qed.

Lemma ioget_eutt_ret {T} err (o : option T) a : ioget (E := E) err o ≈ Ret a -> o = Some a.
Proof.
  move=> h; have : Leaf a (ioget (E := E) err o) by rewrite h; exact: Leaf_Ret.
  clear h; case: o => [v | ] /=; first by move=> /LeafRet ->.
  by move=> /LeafVis [[]].
Qed.

Lemma Leaf_iresult {T} (r : exec T) a : Leaf a (iresult (E := E) r) -> r = ok a.
Proof.
  case: r => [v | e] /=; first by move=> /LeafRet ->.
  by move=> /LeafVis [[]].
Qed.

Lemma lterm_of_ilsem (cond : lstate -> bool) s r :
  Leaf r (ilsem (E := E) P cond s) -> lterm cond s.
Proof.
  rewrite /ilsem /while => hL.
  have key : forall (i : lstate) (ir : lstate + lstate), lterm_inv cond s i ->
      Leaf ir (while_body cond (istep (E := E) P) i) ->
      sum_pred (lterm_inv cond s) (fun r0 => exists n, lsem_body_n P cond n s = ok (inr r0)) ir.
  + move=> i ir hi; rewrite (i_lsem_body P cond i) => hL'.
    have hb := Leaf_iresult hL'; clear hL'.
    case: ir hb => [i' | r'] hb /=.
    + move=> n r' h; apply: (hi n.+1); by rewrite /= hb.
    by apply: (hi 1); rewrite /= hb.
  have hinv : lterm_inv cond s s by move=> n r' h; exists n.
  have [n hn] := @Leaf_iter_inv _ _ _ _ _ _ _ key hinv r hL.
  by exists n, r.
Qed.

Lemma lterm_of_exportcall fn es r :
  ilsem_exportcall (E := E) P fn es ≈ Ret r ->
  lterm (endpc P fn) (ls_export_initial (escs es) (emem es) (evm es) fn).
Proof.
  rewrite /ilsem_exportcall => h.
  have [fd [_ {}h]] := eutt_inv_bind_ret _ _ _ h.
  have [u [_ {}h]] := eutt_inv_bind_ret _ _ _ h.
  have [s' [hs _]] := eutt_inv_bind_ret _ _ _ h.
  apply: (lterm_of_ilsem (r := s')); rewrite hs; exact: Leaf_Ret.
Qed.

(* Ghost mix-step semantics, with calls as events. *)
Definition gmix_ilstep (g : gstate) : itree (gCallE +' E) gstate :=
  g' <- iresult (gstep g);;
  match gis_call g with
  | Some fn =>
    g'' <- trigger_inl1 (Call fn g');;
    if gcheck_call g g'' then Ret g''
    else Exception.throw ErrSemUndef
  | None => Ret g'
  end.

Definition gmix_ilsteps (cond : gstate -> bool) (g : gstate) := while cond gmix_ilstep g.

Definition ghandle_call (T : Type) (c : gCallE T) : itree (gCallE +' E) T :=
  match c in (CallE _ _ T0) return (itree (gCallE +' E) T0) with
  | Call fn g => gmix_ilsteps (gfun_cond fn) g
  end.

Definition gmix_ilsem_fun (fn : funname) (g : gstate) : itree E gstate :=
  mrec ghandle_call (Call fn g).

Definition gmix_ilsem (cond : gstate -> bool) (g : gstate) : itree E gstate :=
  interp_mrec ghandle_call (gmix_ilsteps cond g).

Lemma gmix_ilsteps_eq cond g :
  gmix_ilsteps cond g ≈ mix_steps gistep gis_call gcheck_call cond g.
Proof.
  apply eutt_iter' with eq => // {}g _ <-.
  rewrite /while_body; case: ifP => _.
  + apply eutt_clo_bind with eq.
    + rewrite /gmix_ilstep /mix_step.
      apply eutt_clo_bind with eq.
      + rewrite /gistep /iresult /=; case: gstep => [g' | e] /=.
        + rewrite translate_ret; reflexivity.
        by rewrite translate_vis; apply eqit_Vis => -[].
      by move=> ? _ <-; reflexivity.
    by move=> ? _ <-; apply eqit_Ret; constructor.
  by apply eqit_Ret; constructor.
Qed.

Lemma gmix_ilsem_gilsem fn g :
  xrutt (errcutoff (is_error wE)) nocutoff RPre_eq RPost_eq eq
    (gmix_ilsem (fun g => endpc P fn (gls g)) g) (gilsem (fun g => endpc P fn (gls g)) g).
Proof.
  have -> : gmix_ilsem (fun g => endpc P fn (gls g)) g ≈
            mix_sem gistep gfun_cond gis_call gcheck_call (fun g => endpc P fn (gls g)) g.
  + apply Proper_interp_mrec.
    + by move=> _ [] fn' {}g /=; apply gmix_ilsteps_eq.
    by apply gmix_ilsteps_eq.
  have -> : gilsem (fun g => endpc P fn (gls g)) g ≈
            ss_sem gistep (fun g => endpc P fn (gls g)) g by reflexivity.
  apply: mix_sem_ss_sem => {}g; rewrite /gistep.
  case h: gstep => [g' | e].
  - apply eqit_Ret; split => //.
    case h': gis_call => [fn' | //] g''.
    rewrite /gfun_cond /handle_call_cond.
    suff -> : fn_is_export P fn' = false.
    - by move=> /andP [/eqP ->]; rewrite /endpc eqxx; case: eqP => [->|].
    have [hstep _] := gstepE h.
    move: h' hstep; rewrite /gis_call /step /is_call /eval_instr.
    by case: find_instr => [[ii [] // [x|] [fn'' lbl]] | //] /= [<-];
      t_xrbindP=> /negPf ->.
  by apply eqit_Vis => -[].
Qed.

Lemma gmix_ilsteps_0 cond g : ~~ cond g -> gmix_ilsteps cond g ≅ Ret g.
Proof. by rewrite /gmix_ilsteps while.unfold_while => /negbTE ->; reflexivity. Qed.

Lemma gmix_ilsteps_split (cond1 cond2 : gstate -> bool) g :
  (forall g, cond1 g -> cond2 g) ->
  gmix_ilsteps cond2 g ≅ ITree.bind (gmix_ilsteps cond1 g) (gmix_ilsteps cond2).
Proof. exact: while.split_while_imp. Qed.

Lemma step_gmix_ilsteps (cond : gstate -> bool) g :
  cond g -> gis_call g = None ->
  gmix_ilsteps cond g ≈
  match gstep g with
  | Ok g2 => gmix_ilsteps cond g2
  | Error e => Exception.throw e
  end.
Proof.
  move=> hc hnc; rewrite {1}/gmix_ilsteps while.unfold_while hc.
  rewrite /gmix_ilstep hnc.
  case: gstep => [g2 | e] /=.
  + by rewrite !bind_ret_l; apply eqit_Tau_l; reflexivity.
  by rewrite !bind_throw; reflexivity.
Qed.

(* ---------------------------------------------------------------------- *)
(* Bridge between plain and ghost mix-step loops                          *)

Section BRIDGE.

(* By [ra_ok f s w], in the state [s] at the entry of [f], the return address
   [w] is where [f] expects it. *)
Context (ra_ok : funname -> lstate -> pointer -> Prop).

Definition call_pre (sg : seq pointer) (okf : bool) : prerel (CallE funname lstate) gCallE :=
  fun T1 T2 e1 e2 =>
    match e1, e2 with
    | Call f s, Call f' g =>
      [/\ f = f', gls g = s, gok g = okf & exists2 w, gsg g = w :: sg & ra_ok f s w]
    end.

Definition call_post (sg : seq pointer) (okf : bool) : postrel (CallE funname lstate) gCallE :=
  fun T1 T2 e1 t1 e2 t2 =>
    match e1 in CallE _ _ T1_ return T1_ -> T2 -> Prop with
    | Call _ _ =>
      match e2 in CallE _ _ T2_ return lstate -> T2_ -> Prop with
      | Call _ _ => fun s g => [/\ gls g = s, gsg g = sg & gok g = okf]
      end
    end t1 t2.

Definition bridge_pre sg okf : prerel (CallE funname lstate +' E) (gCallE +' E) :=
  HeterogeneousRelations.sum_prerel (call_pre sg okf) RPre_eq.

Definition bridge_post sg okf : postrel (CallE funname lstate +' E) (gCallE +' E) :=
  HeterogeneousRelations.sum_postrel (call_post sg okf) (fun _ _ _ _ _ _ => True).

(* Code of [fn] where [cond] holds. It contains no return, its calls put the
   return address where the callee expects it, and its other instructions
   stay in [fn]. *)
Definition bridge_cond (fn : funname) (cond : lstate -> bool) : Prop :=
  [/\ forall s i, cond s -> lfn s = fn -> find_instr P s = Some i -> ~~ is_ret (li_i i),
      forall s s1 f w, cond s -> lfn s = fn -> is_call P s = Some f -> step P s = ok s1 ->
        call_word s = Some w -> ra_ok f s1 w
    & forall s s1, cond s -> lfn s = fn -> is_call P s = None -> step P s = ok s1 -> lfn s1 = fn].

Lemma gbridge fn cond : bridge_cond fn cond ->
  forall s sg okf, lfn s = fn ->
  xrutt (@NoCut_ _) (@NoCut_ _) (bridge_pre sg okf) (bridge_post sg okf)
    (fun s' g' => g' = GState s' sg okf)
    (mix_ilsteps P cond s) (gmix_ilsteps (fun g => cond (gls g)) (GState s sg okf)).
Proof.
  move=> [hnr hcall hfn] s sg okf hs.
  apply xrutt_iter with (RI := fun s g => g = GState s sg okf /\ lfn s = fn) => // {hs}s _ [-> hs].
  rewrite /while_body /=.
  case: ifP => hc; last by apply xrutt_Ret; constructor.
  rewrite /mix_ilstep /gmix_ilstep /istep /gis_call /= !bind_bind.
  case hstep: (step P s) => [s1 | e].
  + rewrite (gstep_ok (g := GState s sg okf) hstep) /= !bind_ret_l.
    case hic: is_call => [f | ]; last first.
    + rewrite gnext_plain //; last by move=> i /(hnr _ _ hc hs).
      rewrite !bind_ret_l; apply xrutt_Ret; constructor; split => //.
      exact: hfn hc hs hic hstep.
    have [w hw ->] := gnext_call sg okf hic hstep.
    rewrite /= !bind_bind /trigger_inl1 /ITree.trigger !bind_vis.
    apply xrutt_Vis.
    + by apply/sum_prerelP => /=; split => //; exists w => //; apply: hcall hc hs hic hstep hw.
    move=> a1 a2 /sum_postrelP /= [<- hsg hok]; rewrite !bind_ret_l /gcheck_call.
    case: ifP => hcc.
    + rewrite !bind_ret_l; apply xrutt_Ret; constructor; split.
      * by case: (a2) hsg hok => /= ??? -> ->.
      by move: hcc => /andP [/eqP -> _].
    rewrite /Exception.throw !bind_vis; apply xrutt_Vis.
    + by apply/sum_prerelP => /=; exists erefl.
    by move=> [].
  rewrite (gstep_err (g := GState s sg okf) hstep) /= /Exception.throw !bind_vis.
  apply xrutt_Vis; first by apply/sum_prerelP => /=; exists erefl.
  by move=> [].
Qed.

Lemma gbridge_ret fn cond : bridge_cond fn cond ->
  forall s s' sg okf, lfn s = fn ->
  mix_ilsteps P cond s ≈ Ret s' ->
  gmix_ilsteps (fun g => cond (gls g)) (GState s sg okf) ≈ Ret (GState s' sg okf).
Proof.
  move=> hb s s' sg okf hfs hs.
  have h := xrutt_cong_eutt (gbridge hb sg okf hfs) hs.
  case: (xrutt_inv_Ret_l h) => [[r2 [hr hr2]] | [? [? [? [hcut _]]]]]; last by [].
  by subst r2; apply: euttge_sub_eutt.
Qed.

End BRIDGE.

End MIX.

End RA.

(* ---------------------------------------------------------------------- *)
(* A pass that appends code to the body of an export                       *)

Section EXTEND.

Context
  {asm_op syscall_state : Type}
  {ep : EstateParams syscall_state}
  {spp : SemPexprParams}
  {sip : SemInstrParams asm_op syscall_state}
  {ovm_i : one_varmap_info}
  {vinfo : veneer_info}
  {lbll: label_layout}
  (lp lp' : lprog).

Hypothesis hstep : forall s s1, step lp s = ok s1 -> step lp' s = ok s1.
Hypothesis hfind : forall s i, find_instr lp s = Some i -> find_instr lp' s = Some i.
Hypothesis hlab : label_in_lprog lp' = label_in_lprog lp.
Hypothesis hrsp : lp_rsp lp' = lp_rsp lp.
Hypothesis hlbl : forall s l, get_label_after_pc lp s = ok l -> get_label_after_pc lp' s = ok l.

Lemma lra_next_extend s sg sg1 i :
  find_instr lp s = Some i -> lra_next lp s sg sg1 -> lra_next lp' s sg sg1.
Proof using hfind hlab hlbl hrsp.
  move=> hi; rewrite /lra_next (hfind hi) hi.
  case: (li_i i) => //.
  + move=> o d [w]; rewrite /call_word.
    case hl: get_label_after_pc => [l | //] hw ->.
    by exists w => //; rewrite (hlbl hl) hlab.
  by move=> [w]; rewrite /ret_word hrsp => hw ->; exists w.
Qed.

Variables (fn : funname) (lfd lfd' : lfundef) (cmd : lcmd).
Hypothesis hget : get_fundef (lp_funcs lp) fn = Some lfd.
Hypothesis hget' : get_fundef (lp_funcs lp') fn = Some lfd'.
Hypothesis hbody : lfd_body lfd' = lfd_body lfd ++ cmd.

Lemma lra_run_extend :
  (forall s sg, lfn s = fn -> lpc s = size (lfd_body lfd) ->
     lterm lp' (endpc lp' fn) s -> lra_run lp' (endpc lp' fn) s sg) ->
  forall s sg, lra_run lp (endpc lp fn) s sg -> lterm lp' (endpc lp' fn) s ->
    lra_run lp' (endpc lp' fn) s sg.
Proof using hstep hfind hlab hlbl hrsp hget hget' hbody.
  move=> htail s sg; elim => {s sg} [s sg hc | s sg s1 sg1 hc hs hn _ ih] hterm.
  + move: hc; rewrite /endpc hget; case: eqP => [hfn | //] /negPn /eqP hpc.
    by apply: htail.
  have [i hi] := step_find hs.
  have hc' : endpc lp' fn s.
  + move: hc hi; rewrite /endpc /find_instr hget hget'; case: eqP => // <-.
    rewrite hget /= hbody size_cat => _ hi.
    have h := onth_size hi.
    by apply/eqP => heq; move: h; rewrite heq ltnNge leq_addr.
  apply: (lra_step hc' (hstep hs) (lra_next_extend hi hn)).
  exact: (ih (lterm_step hterm hc' (hstep hs))).
Qed.

End EXTEND.

