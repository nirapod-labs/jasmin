(* * Return-address integrity through the last linear passes *)

(* The linearization proof gives return-address integrity, [lra_run] in
   lang/linear_ra.v, for the run of an export of the linearized program.
   Three more passes of the back end then transform the linear program:
   - stack zeroization, which appends a command to the body of an export.
   - register clearing, which appends a command to the body of an export.
   - tunneling, which redirects jumps to the end of chains of labels and
     local gotos.
   Each pass keeps [lra_run], for a terminating run of the transformed
   program:
   - [sz_lra_run] and [cr_lra_run]. Steps of the old body are steps of the
     new one. The appended command is plain, without call or return, and
     its steps stay in it.  This needs the shape of the command that the
     architecture emits ([sz_cmd_ok], [cr_cmd_ok]), proved for each
     architecture in ra_x86.v and ra_armv8a.v.
   - [tunnel_lra_run]. A redirected jump skips steps of the old program that
     only execute labels and local gotos. [tunnel_plan_wf_ra] is the proof of
     [it_tunneling_proof.tunnel_plan_wf] with plain stretches in place of
     runs. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq.
From Coq Require Import Utf8.
Require oseq.
Require Import seq_extra utils compiler_util label linear linear_sem linear_facts linear_util
  linear_ra psem it_sems_one_varmap.
Require Import stack_zeroization stack_zeroization_proof clear_registers
  clear_registers_proof tunneling unionfind it_tunneling_proof.

Set SsrOldRewriteGoalsOrder.

#[local] Existing Instance withsubword.
#[local] Existing Instance do_enforce_defined_variables.

(* ---------------------------------------------------------------------- *)
(* Shape of the appended commands                                          *)

Section SHAPE.

Context {asm_op : Type} {asmop : asmOp asm_op}.

(* The command may contain operations, labels, and branches to the fresh
   label that it receives. *)
Definition sz_instr_ok (lbl : label) (i : linstr) : bool :=
  match li_i i with
  | Lopn _ _ _ | Lalign | Llabel _ _ => true
  | Lcond _ l => l == lbl
  | _ => false
  end.

Definition sz_cmd_ok (szparams : stack_zeroization_params) : Prop :=
  forall szs rspn lbl ws_align ws stk_max cmd vars,
    szp_cmd szparams szs rspn lbl ws_align ws stk_max = ok (cmd, vars) ->
    all (sz_instr_ok lbl) cmd.

(* The command contains only operations. *)
Definition cr_instr_ok (i : linstr) : bool :=
  if li_i i is Lopn _ _ _ then true else false.

Definition cr_cmd_ok (crparams : clear_registers_params) : Prop :=
  forall crs xs cmd vars, crp_cmd crparams crs xs = ok (cmd, vars) -> all cr_instr_ok cmd.

End SHAPE.

Section WITH_PARAMS.

Context
  {asm_op syscall_state : Type}
  {ep : EstateParams syscall_state}
  {spp : SemPexprParams}
  {sip : SemInstrParams asm_op syscall_state}
  {ovm_i : one_varmap_info}
  {vinfo : veneer_info}
  {lbll: label_layout}.

(* ---------------------------------------------------------------------- *)
(* Steps of plain instructions                                             *)

Lemma all_onth_ra {T} (P : pred T) c i x : all P c -> oseq.onth c i = Some x -> P x.
Proof.
  elim: c i => [ | y c ih] [ | i] //= /andP [hy hc]; [by move=> [<-] | exact: ih].
Qed.

Lemma step_next P s s1 i :
  find_instr P s = Some i -> step P s = ok s1 ->
  match li_i i with
  | Lopn _ _ _ | Lalign | Llabel _ _ => true
  | _ => false
  end ->
  lfn s1 = lfn s /\ lpc s1 = (lpc s).+1.
Proof.
  rewrite /step => -> ; rewrite /eval_instr.
  case: (li_i i) => //=.
  + by move=> xs o es; t_xrbindP => *; subst.
  + by move=> [<-].
  by move=> k l [<-].
Qed.

Lemma eval_jump_local P fn lfd lbl s s1 :
  get_fundef (lp_funcs P) fn = Some lfd ->
  eval_jump P (fn, lbl) s = ok s1 ->
  exists2 pc, find_label lbl (lfd_body lfd) = ok pc & lfn s1 = fn /\ lpc s1 = pc.+1.
Proof.
  move=> hget; rewrite /eval_jump hget /=; t_xrbindP => pc hpc <-.
  by exists pc.
Qed.

Lemma find_label_fresh lbl c1 c2 pc :
  ~ has (is_label lbl) c1 ->
  find_label lbl (c1 ++ c2) = ok pc ->
  size c1 <= pc < size (c1 ++ c2).
Proof.
  move=> /negP hn; rewrite /find_label find_cat (negbTE hn).
  case: ifP => // hlt [<-].
  by rewrite leq_addr hlt.
Qed.

(* ---------------------------------------------------------------------- *)
(* Stack zeroization                                                      *)

Section SZ.

Context
  (szparams : stack_zeroization_params)
  (hszparams : h_stack_zeroization_params szparams)
  (szs_of_fn : funname -> option (stack_zero_strategy * wsize)).


Hypothesis hszcmd : sz_cmd_ok szparams.

Lemma stack_zeroization_lfd_cat rspn fn lfd lfd' :
  stack_zeroization_lfd szparams szs_of_fn rspn fn lfd = ok lfd' ->
  exists2 cmd, lfd_body lfd' = lfd_body lfd ++ cmd & all (sz_instr_ok (next_lfd_lbl lfd)) cmd.
Proof using hszcmd.
  rewrite /stack_zeroization_lfd.
  case: szs_of_fn => [[szs ws] | ]; last by move=> [<-]; exists [::]; rewrite ?cats0.
  case: andb; last by move=> [<-]; exists [::]; rewrite ?cats0.
  rewrite /stack_zeroization_lfd_body.
  t_xrbindP=> _ _ _ [cmd vars] hcmd.
  t_xrbindP=> _ _ <- /=.
  by exists cmd => //; apply: hszcmd hcmd.
Qed.

Lemma sz_lra_run lp lp' fn lfd s sg :
  stack_zeroization_lprog szparams szs_of_fn lp = ok lp' ->
  get_fundef (lp_funcs lp) fn = Some lfd ->
  lra_run lp (endpc lp fn) s sg -> lterm lp' (endpc lp' fn) s ->
  lra_run lp' (endpc lp' fn) s sg.
Proof using hszparams hszcmd.
  move=> hsz hget.
  have [lfd' hzero hget'] := stack_zeroization_lprog_get_fundef hsz hget.
  have [cmd hbody hall] := stack_zeroization_lfd_cat hzero.
  have [_ hrsp _] := stack_zeroization_lprog_invariants hsz.
  have hstep : forall s0 s1, step lp s0 = ok s1 -> step lp' s0 = ok s1.
  + by move=> s0 s1; apply: (stack_zeroization_lprog_lsem1 hszparams hsz).
  have hfind : forall s0 i, find_instr lp s0 = Some i -> find_instr lp' s0 = Some i.
  + by move=> s0 i; apply: (stack_zeroization_proof.find_instrP hsz).
  have hlab := stack_zeroization_proof.label_in_lprogP hszparams hsz.
  have hlbl : forall s0 l, get_label_after_pc lp s0 = ok l -> get_label_after_pc lp' s0 = ok l.
  + by move=> s0 l; apply: (stack_zeroization_proof.get_label_after_pcP hsz).
  apply: (lra_run_extend hstep hfind hlab (esym hrsp) hlbl hget hget' hbody).
  move=> {}s {}sg hfn hpc hterm.
  have hfresh : ~ has (is_label (next_lfd_lbl lfd)) (lfd_body lfd) by apply: next_lfd_lblP.
  have hcmd : forall k i, size (lfd_body lfd) <= k -> oseq.onth (lfd_body lfd') k = Some i ->
      sz_instr_ok (next_lfd_lbl lfd) i.
  + move=> k i hk; rewrite hbody oseq.onth_cat ltnNge hk /= => hi.
    exact: all_onth_ra hall hi.
  have hb : size (lfd_body lfd) <= lpc s <= size (lfd_body lfd').
  + by rewrite hpc leqnn hbody size_cat leq_addr.
  have hcond : forall s0, lfn s0 = fn -> endpc lp' fn s0 = (lpc s0 != size (lfd_body lfd')).
  + by move=> s0 hfn0; rewrite /endpc hfn0 eqxx hget'.
  apply: (lra_run_tail hget' hcond _ _ sg hfn hb hterm).
  + move=> s0 s1 hfn0 /andP [hlo hhi] hs.
    have hfi : oseq.onth (lfd_body lfd') (lpc s0) = Some (nth dummy_linstr (lfd_body lfd') (lpc s0)).
    + exact: linear_facts.onth_nth_size.
    have hfind0 : find_instr lp' s0 = Some (nth dummy_linstr (lfd_body lfd') (lpc s0)).
    + by rewrite /find_instr hfn0 hget'.
    have := hcmd _ _ hlo hfi; rewrite /sz_instr_ok.
    case hi: li_i => //.
    1-3: by move=> _; have [-> ->] := step_next hfind0 hs (ltac:(by rewrite hi));
          split => //; rewrite (leq_trans hlo (leqnSn _)).
    move=> /eqP ?; subst.
    move: hs; rewrite /step hfind0 /eval_instr hi; t_xrbindP => b v _ _.
    case: b.
    + rewrite hfn0 => /(eval_jump_local hget') [pc hpc0 [-> ->]]; split => //.
      move: hpc0; rewrite hbody => /(find_label_fresh hfresh) /andP [h1 h2].
      by rewrite (leq_trans h1 (leqnSn _)).
    move=> [<-] /=; split => //.
    by rewrite (leq_trans hlo (leqnSn _)).
  move=> k i hk hi; have := hcmd _ _ hk hi; rewrite /sz_instr_ok.
  by case: li_i.
Qed.

End SZ.

(* ---------------------------------------------------------------------- *)
(* Register clearing                                                      *)

Section CR.

Context
  (crparams : clear_registers_params)
  (hcrparams : h_clear_registers_params crparams)
  (crs_of_fn : funname -> option clear_registers_strategy).


Hypothesis hcrcmd : cr_cmd_ok crparams.

Lemma clear_registers_lfd_ok lp fn lfd lfd' :
  clear_registers_lfd crparams crs_of_fn lp fn lfd = ok lfd' ->
  exists2 cmd, lfd_body lfd' = lfd_body lfd ++ cmd & all cr_instr_ok cmd.
Proof using hcrcmd.
  move=> /clear_registers_lfdE [[-> _] | [crs [cmd [vars [_ _ hcmd _ _ _ ->]]]]].
  + by exists [::]; rewrite ?cats0.
  by exists cmd => //; apply: hcrcmd hcmd.
Qed.

Lemma cr_lra_run lp lp' fn lfd s sg :
  clear_registers_lprog crparams crs_of_fn lp = ok lp' ->
  get_fundef (lp_funcs lp) fn = Some lfd ->
  lra_run lp (endpc lp fn) s sg -> lterm lp' (endpc lp' fn) s ->
  lra_run lp' (endpc lp' fn) s sg.
Proof using hcrparams hcrcmd.
  move=> hcr hget.
  have [lfd' hcrf hget'] := clear_registers_lprog_get_fundef hcr hget.
  have [cmd hbody hall] := clear_registers_lfd_ok hcrf.
  have [_ hrsp _] := clear_registers_lprog_invariants hcr.
  have hstep : forall s0 s1, step lp s0 = ok s1 -> step lp' s0 = ok s1.
  + by move=> s0 s1; apply: (clear_registers_lprog_lsem1 hcrparams hcr).
  have hfind : forall s0 i, find_instr lp s0 = Some i -> find_instr lp' s0 = Some i.
  + by move=> s0 i; apply: (clear_registers_proof.find_instrP hcrparams hcr).
  have hlab := clear_registers_proof.label_in_lprogP hcrparams hcr.
  have hlbl : forall s0 l, get_label_after_pc lp s0 = ok l -> get_label_after_pc lp' s0 = ok l.
  + by move=> s0 l; apply: (clear_registers_proof.get_label_after_pcP hcrparams hcr).
  apply: (lra_run_extend hstep hfind hlab (esym hrsp) hlbl hget hget' hbody).
  move=> {}s {}sg hfn hpc hterm.
  have hcmd : forall k i, size (lfd_body lfd) <= k -> oseq.onth (lfd_body lfd') k = Some i ->
      cr_instr_ok i.
  + move=> k i hk; rewrite hbody oseq.onth_cat ltnNge hk /= => hi.
    exact: all_onth_ra hall hi.
  have hb : size (lfd_body lfd) <= lpc s <= size (lfd_body lfd').
  + by rewrite hpc leqnn hbody size_cat leq_addr.
  have hcond : forall s0, lfn s0 = fn -> endpc lp' fn s0 = (lpc s0 != size (lfd_body lfd')).
  + by move=> s0 hfn0; rewrite /endpc hfn0 eqxx hget'.
  apply: (lra_run_tail hget' hcond _ _ sg hfn hb hterm).
  + move=> s0 s1 hfn0 /andP [hlo hhi] hs.
    have hfi : oseq.onth (lfd_body lfd') (lpc s0) = Some (nth dummy_linstr (lfd_body lfd') (lpc s0)).
    + exact: linear_facts.onth_nth_size.
    have hfind0 : find_instr lp' s0 = Some (nth dummy_linstr (lfd_body lfd') (lpc s0)).
    + by rewrite /find_instr hfn0 hget'.
    have := hcmd _ _ hlo hfi; rewrite /cr_instr_ok.
    case hi: li_i => // _.
    have [-> ->] := step_next hfind0 hs (ltac:(by rewrite hi)).
    by rewrite hfn0 (leq_trans hlo (leqnSn _)).
  move=> k i hk hi; have := hcmd _ _ hk hi; rewrite /cr_instr_ok.
  by case: li_i.
Qed.

End CR.

(* ---------------------------------------------------------------------- *)
(* Tunneling                                                              *)

Section TUNNEL.

Context (p p' : lprog) (pp' : tunnel_program p = ok p').

Lemma nrun_trans cond s1 s2 s3 : nrun p cond s1 s2 -> nrun p cond s2 s3 -> nrun p cond s1 s3.
Proof.
  elim => // s s' s'' hc hs hpl _ ih h; apply: nrunS hc hs hpl (ih h).
Qed.

(* [it_tunneling_proof.path_to], with a plain stretch in place of a run. *)
Definition path_to_ra fn endpc l l' :=
  forall s1 s2,
    eval_jump p (fn, l) s1 = ok s2 ->
    exists2 s3, nrun p (untilpc endpc) s2 s3 & eval_jump p (fn, l') s1 = ok s3.

Definition path_to0_ra fn endpc l l' :=
  l = l' \/ path_to_ra fn endpc l l'.

Lemma path_to_ra_trans l2 l1 l3 fn endpc :
  path_to_ra fn endpc l1 l2 ->
  path_to_ra fn endpc l2 l3 ->
  path_to_ra fn endpc l1 l3.
Proof.
  move=> h12 h23 s1 s2 hj1.
  have [s3 hsem1 hj2] := h12 s1 s2 hj1.
  rewrite (to_estate_eq_eval_jump p (fn, l2) (eval_jump_to_estate hj1)) in hj2.
  have [s4 hsem2 hj3] := h23 s2 s3 hj2.
  exists s4; first exact: nrun_trans hsem1 hsem2.
  rewrite -hj3.
  apply/to_estate_eq_eval_jump/(eval_jump_to_estate hj1).
Qed.

Lemma path_to0_ra_trans l2 l1 l3 fn endpc :
  path_to0_ra fn endpc l1 l2 ->
  path_to0_ra fn endpc l2 l3 ->
  path_to0_ra fn endpc l1 l3.
Proof.
  move=> [-> // | h1] [ <-| h2].
  + by rewrite /path_to0_ra; auto.
  have := path_to_ra_trans h1 h2; rewrite /path_to0_ra; auto.
Qed.

Definition wf_uf_ra fn endpc (uf:LUF.unionfind) :=
  forall l, path_to0_ra fn endpc l (LUF.find uf l).

(* The proof of [it_tunneling_proof.tunnel_plan_wf_aux], with [path_to_ra].
   Its two one-step paths execute a label and a local goto. *)
Lemma tunnel_plan_wf_ra_aux endpc fn fd :
  wfend p endpc ->
  get_fundef (lp_funcs p) fn = Some fd ->
  let lc := lfd_body fd in
  forall lc2 i lc1 uf,
    lc1 ++ i :: lc2 = lc ->
    (forall l, LUF.find uf l <> l -> l \in labels_of_body lc1) ->
    wf_uf_ra fn endpc uf ->
    wf_uf_ra fn endpc (pairfoldl (tunnel_chart fn) uf i lc2).
Proof using pp'.
  move=> hend hget /=.
  move/andP: (p_wf pp') => -[_ /allInP] /=.
  move=> /(_ _ (get_fundef_in' hget)) /= /andP [hu hgoto].
  elim => //= i2 lc2 ih i1 lc1 uf hcat hfind hwf.
  apply (ih i2 (rcons lc1 i1) (tunnel_chart fn uf i1 i2)).
  + by rewrite cat_rcons.
  + move=> l; rewrite /tunnel_chart labels_of_body_rcons.
    case: i1 hcat => ii1 [] /=; try by move=> > _ /hfind ->.
    case => /=; last by move=> > _ /hfind ->.
    move=> l1 hcat.
    have hl1 : LUF.find uf l1 = l1.
    + case: ((LUF.find uf l1) =P l1) => // /hfind hin.
      move: hu; rewrite -hcat labels_of_body_cat cat_uniq.
      move=> /and3P [_ /hasP] []; exists l1 => //.
      by rewrite labels_of_body_cons /= eqxx.
    case: i2 hcat => ii2 [] /=; try by move=> > _ /hfind ->.
    + case; last by move=> > _ /hfind ->.
      move=> l2 hcat; rewrite LUF.find_union hl1 eq_sym (eq_sym l).
      case: eqP; last by move=> _ /hfind ->.
      move=> <- _; rewrite orbC.
      by case: eqP => // /hfind ->.
    move=> [fn'  l']; case: eqP => _; last by move=> _ /hfind ->.
    move=> hcat; rewrite LUF.find_union hl1 eq_sym (eq_sym l).
    case: eqP; last by move=> _ /hfind ->.
    move=> <- _; rewrite orbC.
    by case: eqP => // /hfind ->.
  rewrite /tunnel_chart.
  case: i1 hcat => ii1 [] // [] // l1 hcat.
  have hl1 : LUF.find uf l1 = l1.
  + case: ((LUF.find uf l1) =P l1) => // /hfind hin.
    move: hu; rewrite -hcat labels_of_body_cat cat_uniq.
    move=> /and3P [_ /hasP] []; exists l1 => //.
    by rewrite labels_of_body_cons /= eqxx.
  have hcond : forall s1, untilpc endpc (setcpc s1 fn (size lc1).+1).
  + move=> s1; rewrite /untilpc /=; apply/eqP => ?; subst endpc.
    move: hend; rewrite /wfend /= hget => hsz.
    have := eval_jump_label2 (p := p) s1 hget hu hcat.
    by move=> [_ + _]; rewrite hsz.
  case: i2 hcat => ii2 [] // [] //.
  + move=> l2 hcat.
    have hl2 : LUF.find uf l2 = l2.
    + case: ((LUF.find uf l2) =P l2) => // /hfind hin.
      move: hu; rewrite -hcat labels_of_body_cat cat_uniq.
      move=> /and3P [_ /hasP] []; exists l2 => //.
      by rewrite !labels_of_body_cons /= eqxx /= orbT.
    move=> l; rewrite LUF.find_union hl1 hl2 eq_sym.
    have p12 : path_to_ra fn endpc l1 l2.
    + move=> s1 s2.
      have [hj hsz hfindi]:= eval_jump_label2 s1 hget hu hcat.
      rewrite hj => -[?]; subst s2.
      exists (setcpc s1 fn (size lc1).+2).
      + apply: (nrunS (hcond s1)); last exact: nrun0.
        + by rewrite /step hfindi.
        by rewrite hfindi => _ [<-].
      rewrite -cat_rcons in hcat.
      by have := eval_jump_label s1 hget hu hcat; rewrite size_rcons.
    case: eqP => hfl; last by apply hwf.
    apply path_to0_ra_trans with l1.
    + by rewrite -hfl; apply hwf.
    by rewrite /path_to0_ra; auto.
  move=> fn' l2; case: eqP => // ? hcat; subst fn'.
  move=> l; rewrite LUF.find_union hl1 eq_sym.
  have p12 : path_to_ra fn endpc l1 l2.
  + move=> s1 s2.
    have [hj hsz hfindi]:= eval_jump_label2 s1 hget hu hcat.
    rewrite hj => -[?]; subst s2.
    move: hgoto; rewrite -hcat /goto_targets pmap_cat /= all_cat /=.
    move=> /and3P [_ + _]; rewrite eqxx /= hcat => /labels_of_find [pc hpc].
    exists (setcpc s1 fn pc.+1).
    + apply: (nrunS (hcond s1)); last exact: nrun0.
      + by rewrite /step hfindi /= /eval_instr /= hget /= hpc /=.
      by rewrite hfindi => _ [<-].
    by rewrite hget /= hpc.
  case: eqP => hfl; last by apply hwf.
  apply path_to0_ra_trans with l1; first by rewrite -hfl; apply hwf.
  apply path_to0_ra_trans with l2; last by apply hwf.
  rewrite /path_to0_ra; auto.
Qed.

Lemma tunnel_plan_wf_ra endpc fn fd :
  wfend p endpc ->
  get_fundef (lp_funcs p) fn = Some fd ->
  let lc := lfd_body fd in
  let uf := tunnel_plan fn LUF.empty lc in
  wf_uf_ra fn endpc uf.
Proof using pp'.
  move=> hend hget /=.
  rewrite /tunnel_plan.
  case heq : (lfd_body fd) => /= [ | i lc2].
  + by move=> l; rewrite LUF.find_empty /path_to0_ra; auto.
  have /= /(_ lc2 i [::]):= tunnel_plan_wf_ra_aux hend hget.
  rewrite heq /=; apply => // l; rewrite LUF.find_empty /path_to0_ra; auto.
Qed.

Lemma lra_next_tunnel s sg sg1 i :
  find_instr p s = Some i -> find_instr p' s = Some i ->
  lra_next p s sg sg1 -> lra_next p' s sg sg1.
Proof using pp'.
  move=> hi hi'; rewrite /lra_next hi hi'.
  case: (li_i i) => //.
  + move=> o d [w]; rewrite /call_word (get_label_after_pcE pp') (label_in_lprogE pp').
    by move=> hw ->; exists w.
  by move=> [w]; rewrite /ret_word (lp_rspE pp') => hw ->; exists w.
Qed.

Lemma is_cr_tunnel_bore fn uf i : is_cr (li_i (tunnel_bore fn uf i)) = is_cr (li_i i).
Proof. by case: i => ii [] //= [fn' l']; case: eqP. Qed.

Lemma tunnel_lra_run endpc s sg :
  wfend p endpc ->
  lra_run p (untilpc endpc) s sg -> lterm p' (untilpc endpc) s ->
  lra_run p' (untilpc endpc) s sg.
Proof using pp'.
  move=> hend hr [n [s' hn]].
  elim: n s sg hr hn => [ | n ih] s sg hr //=.
  rewrite /lsem_body; case: ifP => hc; last by move=> _; apply: lra_end; rewrite hc.
  case hs': (step p' s) => [s1' | //] /= hn.
  have [s1 [sg1 [hs hnext hr1]]] := lra_run_inv hr hc.
  have := find_instrE pp' s.
  case hi: (find_instr p s) => [i | ]; last by move=> hnone; move: hs'; rewrite /step hnone.
  move=> [fd hget]; cbv zeta => hi'.
  set uf := tunnel_plan _ _ _ in hi'.
  have hwf : wf_uf_ra (lfn s) endpc uf := tunnel_plan_wf_ra hend hget.
  (* the step of [p'] is the step of [p] *)
  have hsame : tunnel_bore (lfn s) uf i = i -> lra_run p' (untilpc endpc) s sg.
  + move=> heq; rewrite heq in hi'.
    have ? : s1' = s1.
    + by move: hs hs'; rewrite /step hi hi' (eval_instr_eq pp') => -> [<-].
    subst s1'.
    apply: (lra_step hc hs' (lra_next_tunnel hi hi' hnext)).
    exact: ih hr1 hn.
  (* a redirected jump, plain, with the stack unchanged *)
  have hjump : ~~ is_cr (li_i i) -> lra_run p (untilpc endpc) s1' sg ->
               lra_run p' (untilpc endpc) s sg.
  + move=> hpl hr'.
    apply: (lra_step hc hs' _ (ih _ _ hr' hn)).
    by apply: lra_next_plain'; rewrite hi' => _ [<-]; rewrite is_cr_tunnel_bore.
  have hpath : forall l', path_to0_ra (lfn s) endpc l' (LUF.find uf l') ->
      LUF.find uf l' <> l' ->
      eval_jump p (lfn s, l') s = ok s1 ->
      eval_jump p (lfn s, LUF.find uf l') s = ok s1' ->
      lra_run p (untilpc endpc) s1' sg1.
  + move=> l' [heq | hp] hne hj1 hj2; first by case: hne.
    have [s3 hn3 hj3] := hp _ _ hj1.
    move: hj2; rewrite hj3 => -[<-].
    exact: lra_run_nrun hn3 hr1.
  case: i hi hi' hs hnext hsame hjump hpath => ii [] /=;
    try by move=> *; match goal with h : _ = _ -> lra_run _ _ _ _ |- _ => apply: h end.
  + move=> [fn' l'] hi hi' hs hnext hsame hjump hpath.
    case: eqP hi' => [heqf | hnef] hi'; last by apply: hsame; rewrite /=; case: eqP.
    subst fn'.
    case: (LUF.find uf l' =P l') => [heql | hnel].
    + by apply: hsame; rewrite /= eqxx heql.
    have ? : sg1 = sg by move: hnext; rewrite /lra_next hi.
    subst sg1.
    apply: hjump => //.
    move: hs hs'; rewrite /step hi hi' (eval_instr_eq pp') /eval_instr /= => hj1 hj2.
    exact: hpath (hwf l') hnel hj1 hj2.
  move=> e l' hi hi' hs hnext hsame hjump hpath.
  case: (LUF.find uf l' =P l') => [heql | hnel].
  + by apply: hsame; rewrite /= heql.
  have ? : sg1 = sg by move: hnext; rewrite /lra_next hi.
  subst sg1.
  apply: hjump => //.
  move: hs hs'; rewrite /step hi hi' (eval_instr_eq pp') /eval_instr /=.
  t_xrbindP => b v hv hb + b' v' hv' hb'.
  rewrite hv in hv'; case: hv' => ?; subst v'.
  rewrite hb in hb'; case: hb' => ?; subst b'.
  case: b {hb}.
  + by move=> hj1 hj2; exact: hpath (hwf l') hnel hj1 hj2.
  by move=> [?] [?]; subst.
Qed.

End TUNNEL.

End WITH_PARAMS.
