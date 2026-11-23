From Paco Require Import paco.

From ITree Require Import
  ITree
  ITreeFacts
  Basics.HeterogeneousRelations
  Interp.Recursion
  Eq.Rutt
  Eq.RuttFacts.

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype ssralg.
From Coq Require Import ZArith.

Require Import
  while
  label
  psem
  one_varmap
  linear
  linear_util
  linear_sem
  linear_facts.
Require Import seq_extra compiler_util relational_logic.
Require stack_zeroization_proof.
Require Export clear_registers.

#[local] Existing Instance withsubword.

Definition set_flags (vm : Vm.t) (fs : seq (var * bool)) : Vm.t :=
  foldl (fun vm fb => vm.[fb.1 <- Vbool fb.2]) vm fs.

Lemma set_flags_eq_ex vm fs : vm =[\ sv_of_list fst fs ] set_flags vm fs.
Proof.
  elim: fs vm => [|[f b] fs ih] vm /=; first by [].
  apply: (eq_exT (vm2 := vm.[f <- Vbool b])); last first.
  + apply: (eq_exI (s2 := sv_of_list fst fs)); last exact: ih.
    by rewrite sv_of_list_cons /=; SvD.fsetdec.
  move=> y hy; rewrite Vm.setP_neq //; apply/eqP => ?; subst y; apply: hy.
  by rewrite sv_of_list_cons /=; SvD.fsetdec.
Qed.

Lemma set_flagsP vm fs :
  uniq (map fst fs) ->
  (forall f b, (f, b) \in fs -> vtype f = abool) ->
  forall f b, (f, b) \in fs -> (set_flags vm fs).[f] = Vbool b.
Proof.
  elim: fs vm => [|[f1 b1] fs ih] vm //= /andP [hf1 huniq] hty f b.
  rewrite in_cons => /orP [/eqP [-> ->] | hin]; last first.
  + by apply: ih => // f' b' h; apply: (hty f' b'); rewrite in_cons h orbT.
  rewrite -(@set_flags_eq_ex _ fs f1); last by move=> /sv_of_listP; apply/negP.
  by rewrite Vm.setP_eq (hty f1 b1) // in_cons eqxx.
Qed.

Section WITH_PARAMS.

Context
  {asm_op syscall_state : Type}
  {ep : EstateParams syscall_state}
  {spp : SemPexprParams}
  {sip : SemInstrParams asm_op syscall_state}
  {ovm_i : one_varmap_info} {vinfo : veneer_info}
  {lbll: label_layout}.

Definition cleared (vm : Vm.t) (x : var) : Prop :=
  exists ws, vtype x = aword ws /\ vm.[x] = @Vword ws 0%R.

(* Specification of the architecture-specific command. From its first
   instruction, it reaches its end and changes only variables in [vars], so
   neither memory nor the syscall state. It clears every register in [xs] and
   sets each flag of [flags] to its value. *)
Definition cr_cmd_spec (xs : seq var) (flags : seq (var * bool)) cmd vars : Prop :=
  forall (lp : lprog) fn lc,
  is_linear_of lp fn (lc ++ cmd) ->
  forall ls,
  lfn ls = fn ->
  lpc ls = size lc ->
  exists vm',
    [/\ lsem_n lp (endpc lp fn) ls (setpc (lset_vm ls vm') (size lc + size cmd))
      , lvm ls =[\ vars ] vm'
      , forall x, x \in xs -> cleared vm' x
      & forall f b, (f, b) \in flags -> vm'.[f] = Vbool b
    ].

Definition is_not_label (i : linstr_r) : bool :=
  if i is Llabel _ _ then false else true.

Record h_clear_registers_params (crp : clear_registers_params) :=
  {
    hcrp_cmd_no_lbl : forall crs xs cmd vars,
      crp.(crp_cmd) crs xs = ok (cmd, vars) ->
      all (fun i => is_not_label (li_i i)) cmd;

    hcrp_cmdP : forall crs xs cmd vars,
      crp.(crp_cmd) crs xs = ok (cmd, vars) ->
      cr_cmd_spec xs crp.(crp_flags) cmd vars;
  }.

Lemma label_in_lcmd_not_label (cmd : lcmd) :
  all (fun i => is_not_label (li_i i)) cmd ->
  label_in_lcmd cmd = [::].
Proof.
  elim: cmd => [|[ii i] cmd ih] //= /andP [hi /ih {}ih].
  by case: i hi.
Qed.

Lemma not_has_label (cmd : lcmd) lbl :
  all (fun i => is_not_label (li_i i)) cmd ->
  ~~ has (is_label lbl) cmd.
Proof.
  elim: cmd => [|[ii i] cmd ih] //= /andP [hi /ih {}ih].
  by case: i hi.
Qed.

(* A common shape for the command: one instruction per register, each
   clearing its register and possibly writing some flags [fl], then a few
   instructions [tl] that set flags and possibly a barrier. *)
Section CMD.

Context (fl : Sv.t) (zero : var -> cexec linstr_r).

Definition cr_zero_spec : Prop :=
  forall x i,
    zero x = ok i ->
    ~ Sv.In x fl /\
    forall lp ls,
    exists2 vm',
      eval_instr lp (MkLI dummy_instr_info i) ls = ok (lnext_pc (lset_vm ls vm'))
      & lvm ls =[\ Sv.add x fl ] vm' /\ cleared vm' x.

Lemma cr_zero_cmdP lp fn xs cs :
  cr_zero_spec ->
  mapM zero xs = ok cs ->
  forall lc lc',
  is_linear_of lp fn (lc ++ map (MkLI dummy_instr_info) cs ++ lc') ->
  forall ls,
  lfn ls = fn ->
  lpc ls = size lc ->
  exists vm',
    [/\ lsem_n lp (endpc lp fn) ls (setpc (lset_vm ls vm') (size lc + size cs))
      , lvm ls =[\ Sv.union (sv_of_list id xs) fl ] vm'
      , forall x, x \in xs -> cleared vm' x
      & forall x, x \in xs -> ~ Sv.In x fl ].
Proof.
  move=> hzero; elim: xs cs => [ | x xs ih] /=.
  + move=> _ [<-] lc lc' _ ls _ hpc; exists (lvm ls); split => //.
    rewrite addn0 -hpc.
    by case: ls {hpc} => *; apply lsem_n_0.
  t_xrbindP=> _ i hi cs' his <- lc lc' hlin ls hfn hpc.
  have [hxfl /(_ lp ls) [vm1 hev [heq1 hx1]]] := hzero x i hi.
  have hlin' :
    is_linear_of lp fn
      ((lc ++ [:: MkLI dummy_instr_info i])
        ++ map (MkLI dummy_instr_info) cs' ++ lc').
  + by rewrite -catA.
  have [|vm2 [hsem2 heq2 hxs2 hfl2]] :=
    ih cs' his _ _ hlin' (lnext_pc (lset_vm ls vm1)) hfn.
  + by rewrite /= hpc size_cat addn1.
  exists vm2; split.
  + apply: (lsem_n_eval_lin (n := 0) hlin hfn) => //.
    * by rewrite addn0.
    * exact: hev.
    by move: hsem2; rewrite /= size_cat /= addn1 addSnnS.
  + apply: (eq_exT (vm2 := vm1)).
    * by apply: eq_exI heq1; rewrite sv_of_list_cons; SvD.fsetdec.
    by apply: eq_exI heq2; rewrite sv_of_list_cons; SvD.fsetdec.
  + move=> y; rewrite in_cons => /orP [/eqP -> | hy]; last exact: hxs2.
    case hxin: (x \in xs); first exact: hxs2.
    have heqx : vm1.[x] = vm2.[x].
    + apply: heq2 => /Sv.union_spec [/sv_of_listP | //].
      by rewrite map_id hxin.
    by move: hx1; rewrite /cleared heqx.
  move=> y; rewrite in_cons => /orP [/eqP -> // | ]; exact: hfl2.
Qed.

Lemma cr_cmd_specI xs flags cs tl vars :
  cr_zero_spec ->
  mapM zero xs = ok cs ->
  (forall lp fn lc ls,
     is_linear_of lp fn (lc ++ map (MkLI dummy_instr_info) tl) ->
     lfn ls = fn ->
     lpc ls = size lc ->
     (forall x, x \in xs -> cleared (lvm ls) x) ->
     exists vm',
       [/\ lsem_n lp (endpc lp fn) ls (setpc (lset_vm ls vm') (size lc + size tl))
         , lvm ls =[\ fl ] vm'
         & forall f b, (f, b) \in flags -> vm'.[f] = Vbool b ]) ->
  Sv.Subset (Sv.union (sv_of_list id xs) fl) vars ->
  cr_cmd_spec xs flags (map (MkLI dummy_instr_info) (cs ++ tl)) vars.
Proof.
  move=> hzero his htl hsub lp fn lc.
  rewrite map_cat => hlin ls hfn hpc.
  have [vm1 [hsem1 heq1 hxs1 hfl1]] :=
    cr_zero_cmdP hzero his (lc' := map (MkLI dummy_instr_info) tl) hlin hfn hpc.
  have hlin2 :
    is_linear_of lp fn
      ((lc ++ map (MkLI dummy_instr_info) cs) ++ map (MkLI dummy_instr_info) tl).
  + by rewrite -catA.
  have [|vm2 [hsem2 heq2 hflags]] :=
    htl lp fn _ (setpc (lset_vm ls vm1) (size lc + size cs)) hlin2 hfn _ hxs1.
  + by rewrite /= size_cat size_map.
  exists vm2; split.
  + apply: (lsem_n_trans hsem1).
    by move: hsem2; rewrite /= !size_cat !size_map addnA.
  + apply: (eq_exT (vm2 := vm1)).
    * by apply: eq_exI heq1.
    by apply: eq_exI heq2; SvD.fsetdec.
  + move=> x hx; rewrite /cleared -(heq2 x (hfl1 x hx)).
    exact: hxs1.
  exact: hflags.
Qed.

End CMD.

Section CLEAR_REGISTERS.

Context
  (crparams : clear_registers_params)
  (hcrparams : h_clear_registers_params crparams)
  (crs_of_fn : funname -> option clear_registers_strategy).

Notation crp_cmd := (crp_cmd crparams).
Notation clear_registers_lfd := (clear_registers_lfd crparams crs_of_fn).
Notation clear_registers_lprog := (clear_registers_lprog crparams crs_of_fn).

Lemma clear_registers_lprog_invariants lp lp' :
  clear_registers_lprog lp = ok lp'
  -> [/\ lp_rip lp = lp_rip lp'
       , lp_rsp lp = lp_rsp lp'
       & lp_globs lp = lp_globs lp'].
Proof.
  rewrite /clear_registers.clear_registers_lprog.
  by t_xrbindP=> lp_funs _ <-.
Qed.

Lemma clear_registers_lprog_get_fundef_aux lp lp' fn :
  clear_registers_lprog lp = ok lp' ->
  if get_fundef lp.(lp_funcs) fn is Some lfd then
    exists2 lfd',
      clear_registers_lfd lp.(lp_rsp) fn lfd = ok lfd' &
      get_fundef lp'.(lp_funcs) fn = Some lfd'
  else get_fundef lp'.(lp_funcs) fn = None.
Proof.
rewrite /clear_registers.clear_registers_lprog.
by t_xrbindP=> lp_funs /(get_map_cfprog_name_gen_aux fn) + <- /=.
Qed.

Lemma clear_registers_lprog_get_fundef lp lp' fn lfd :
  clear_registers_lprog lp = ok lp' ->
  get_fundef lp.(lp_funcs) fn = Some lfd ->
  exists2 lfd',
    clear_registers_lfd lp.(lp_rsp) fn lfd = ok lfd' &
    get_fundef lp'.(lp_funcs) fn = Some lfd'.
Proof. by move=> /(clear_registers_lprog_get_fundef_aux fn) /[swap] ->. Qed.

(* The pass leaves [lfd] unchanged, or appends a command to its body. *)
Lemma clear_registers_lfdE rspn fn lfd lfd' :
  clear_registers_lfd rspn fn lfd = ok lfd' ->
  lfd' = lfd /\ (crs_of_fn fn = None \/ ~~ lfd_export lfd) \/
  exists crs cmd vars,
    [/\ crs_of_fn fn = Some crs
      , lfd_export lfd
      , crp_cmd crs (cleared_regs crparams rspn lfd) = ok (cmd, vars)
      , disjoint vars (cr_kept rspn lfd)
      & lfd' = map_lfundef (cat^~ cmd) lfd ].
Proof.
  rewrite /clear_registers.clear_registers_lfd.
  case hcrs: crs_of_fn => [crs|]; last by move=> [<-]; left; auto.
  case hexp: lfd_export; last by move=> [<-]; left; auto.
  rewrite /clear_registers_lfd_body.
  t_xrbindP=> -[cmd vars] hcmd.
  t_xrbindP=> hdisj <-.
  by right; exists crs, cmd, vars; split.
Qed.

Lemma clear_registers_lfd_invariants rspn fn lfd lfd' :
  clear_registers_lfd rspn fn lfd = ok lfd' ->
  [/\ lfd_info lfd = lfd_info lfd'
    , lfd_align lfd = lfd_align lfd'
    , lfd_tyin lfd = lfd_tyin lfd'
    , lfd_arg lfd = lfd_arg lfd'
    , lfd_tyout lfd = lfd_tyout lfd'
    , lfd_res lfd = lfd_res lfd'
    , lfd_export lfd = lfd_export lfd'
    , lfd_callee_saved lfd = lfd_callee_saved lfd'
    , lfd_stk_max lfd = lfd_stk_max lfd'
    & lfd_frame_size lfd = lfd_frame_size lfd'
    /\ lfd_align_args lfd = lfd_align_args lfd'].
Proof. by move=> /clear_registers_lfdE [[-> _] | [crs [cmd [vars [_ _ _ _ ->]]]]]. Qed.

Lemma clear_registers_lfd_cat rspn fn lfd lfd' :
  clear_registers_lfd rspn fn lfd = ok lfd' ->
  exists cmd,
    [/\ label_in_lcmd cmd = [::]
      & lfd' = map_lfundef (cat^~ cmd) lfd ].
Proof using hcrparams.
  move=> /clear_registers_lfdE [[-> _] | [crs [cmd [vars [_ _ hcmd _ ->]]]]].
  + exists [::]; split => //.
    by case: lfd => > /=; rewrite /map_lfundef /= cats0.
  exists cmd; split => //.
  exact/label_in_lcmd_not_label/(hcrparams.(hcrp_cmd_no_lbl) hcmd).
Qed.

Lemma find_instrP lp lp' s i :
  clear_registers_lprog lp = ok lp' ->
  find_instr lp s = Some i ->
  find_instr lp' s = Some i.
Proof using hcrparams.
  move=> hcrlp.
  rewrite /find_instr.
  case hlfd: get_fundef => [lfd|//].
  have [lfd' /clear_registers_lfd_cat [cmd [_ ->]] ->] :=
    clear_registers_lprog_get_fundef hcrlp hlfd.
  exact: stack_zeroization_proof.onth_cat_l.
Qed.

Lemma get_label_after_pcP lp lp' s lbl :
  clear_registers_lprog lp = ok lp' ->
  get_label_after_pc lp s = ok lbl ->
  get_label_after_pc lp' s = ok lbl.
Proof using hcrparams.
  move=> hcrlp.
  rewrite /get_label_after_pc.
  case hfind: find_instr => [i|//].
  by rewrite (find_instrP hcrlp hfind).
Qed.

Lemma label_in_lcmdP rspn fn lfd lfd' :
  clear_registers_lfd rspn fn lfd = ok lfd' ->
  label_in_lcmd lfd'.(lfd_body) = label_in_lcmd lfd.(lfd_body).
Proof using hcrparams.
  move=> /clear_registers_lfd_cat [cmd [hnoext ->]] /=.
  by rewrite label_in_lcmd_cat hnoext cats0.
Qed.

Lemma label_in_lprogP lp lp' :
  clear_registers_lprog lp = ok lp' ->
  label_in_lprog lp' = label_in_lprog lp.
Proof using hcrparams.
  rewrite /clear_registers.clear_registers_lprog /label_in_lprog.
  t_xrbindP=> lp_funcs' hmap <- /=.
  elim: lp.(lp_funcs) lp_funcs' hmap => [|[fn fd] lp_funcs ih] /=.
  + by move=> _ [<-] /=.
  by t_xrbindP=> _ _ fd' /label_in_lcmdP <- <- lp_funcs' /ih <- <- /=.
Qed.

Lemma find_labelP rspn fn lfd lfd' lbl pc :
  clear_registers_lfd rspn fn lfd = ok lfd' ->
  find_label lbl lfd.(lfd_body) = ok pc ->
  find_label lbl lfd'.(lfd_body) = ok pc.
Proof using hcrparams.
  move=> /clear_registers_lfd_cat [cmd [_ ->]] /=.
  rewrite /find_label -!has_find has_cat find_cat.
  by case: has.
Qed.

Lemma eval_jumpP lp lp' r s1 s2 :
  clear_registers_lprog lp = ok lp' ->
  eval_jump lp r s1 = ok s2 ->
  eval_jump lp' r s1 = ok s2.
Proof using hcrparams.
  move=> hcrlp.
  rewrite /eval_jump.
  case: r => [fn lbl].
  case hlfd: get_fundef => [lfd|] //=.
  have [lfd' hcr ->] /= := clear_registers_lprog_get_fundef hcrlp hlfd.
  by t_xrbindP=> pc /(find_labelP hcr) -> /= ->.
Qed.

Lemma fn_is_exportP lp lp' fn :
  clear_registers_lprog lp = ok lp' ->
  fn_is_export lp' fn = fn_is_export lp fn.
Proof.
  move=> hcrlp; rewrite /fn_is_export.
  case: get_fundef (clear_registers_lprog_get_fundef_aux fn hcrlp) => [lfd|->//].
  by move=> [lfd' /clear_registers_lfd_invariants [_ _ _ _ _ _ -> _ _ _] ->].
Qed.

Lemma eval_instrP lp lp' i s1 s2 :
  clear_registers_lprog lp = ok lp' ->
  eval_instr lp i s1 = ok s2 ->
  eval_instr lp' i s1 = ok s2.
Proof using hcrparams.
  move=> hcrlp.
  rewrite /eval_instr.
  case: i => [ii []] //=.
  + case=> [p|].
    * rewrite (label_in_lprogP hcrlp).
      t_xrbindP=> r nexp lbl /(get_label_after_pcP hcrlp) -> /= w' -> /= vm ->.
      move=> heval.
      rewrite (fn_is_exportP _ hcrlp) nexp.
      exact: eval_jumpP hcrlp heval.
    t_xrbindP=> r nexp w v.
    have [_ <- _] := clear_registers_lprog_invariants hcrlp.
    rewrite (label_in_lprogP hcrlp).
    move=> -> /= -> /= lbl /(get_label_after_pcP hcrlp) -> /= w' -> /= m ->.
    move=> heval.
    rewrite (fn_is_exportP _ hcrlp) nexp.
    exact: eval_jumpP hcrlp heval.
  + t_xrbindP=> w v.
    have [_ <- _] := clear_registers_lprog_invariants hcrlp.
    rewrite (label_in_lprogP hcrlp).
    move=> -> /= -> /= w' -> /= r ->.
    exact: eval_jumpP.
  + by move=> r; apply eval_jumpP.
  + rewrite (label_in_lprogP hcrlp).
    t_xrbindP=> e w v -> /= -> /= r ->.
    exact: eval_jumpP.
  + move=> v lbl. by rewrite (label_in_lprogP hcrlp).
  t_xrbindP=> e lbl b v -> /= -> /=.
  case: b => //.
  case hlfd: get_fundef => [lfd|//] /=.
  have [lfd' hcr ->] /= := clear_registers_lprog_get_fundef hcrlp hlfd.
  by t_xrbindP=> pc /(find_labelP hcr) -> /= ->.
Qed.

Lemma clear_registers_lprog_lsem1 lp lp' s1 s2 :
  clear_registers_lprog lp = ok lp' ->
  step lp s1 = ok s2 ->
  step lp' s1 = ok s2.
Proof using hcrparams.
  move=> hcrlp.
  rewrite /step /find_instr.
  case hlfd: get_fundef => [lfd|//] /=.
  have [lfd' hcr ->] /= := clear_registers_lprog_get_fundef hcrlp hlfd.
  case hpc: oseq.onth => [i|//].
  have [cmd [_ ->]] := clear_registers_lfd_cat hcr.
  rewrite /= (stack_zeroization_proof.onth_cat_l _ hpc).
  by apply eval_instrP.
Qed.

Section ITREE.

Context {E E0: Type -> Type} {wE: with_Error E E0} {rE0 : EventRels E0}.

Section EXPORT.

Context (lp lp' : lprog)
        (pp' : clear_registers_lprog lp = ok lp')
        (fn : funname)
        (lfd : lfundef)
        (cmd : lcmd)
        (hget : get_fundef (lp_funcs lp) fn = Some lfd)
        (hget' : get_fundef (lp_funcs lp') fn = Some (map_lfundef (cat^~ cmd) lfd)).

Let pre s1 s2 :=
  s1 = s2 /\ (lfn s1 = fn -> lpc s1 <= size (lfd_body lfd)).

Let post s1 s2 :=
  s1 = s2 /\ ~endpc lp fn s1.

Lemma iclear_registers_lprog_lsem :
  wkequiv pre (ilsem lp (endpc lp fn)) (ilsem lp' (fun s => endpc lp fn s && endpc lp' fn s)) post.
Proof using hcrparams pp' hget hget'.
  apply wkequiv_iter.
  rewrite /while_body => s _ [<-] hpre.
  case: ifPn => hpc /=; last first.
  + by apply xrutt.xrutt_Ret; constructor; split => //; apply /negP.
  have -> : endpc lp' fn s.
  + move: hpc; rewrite /endpc hget hget' /= size_cat; case: eqP => //.
    move=> h; have := hpre (sym_eq h).
    rewrite leq_eqVlt => /orP [->// | ] hlt _; apply /eqP => heq.
    by have := lt_nm_n (size (lfd_body lfd)) (size cmd); rewrite -heq hlt.
  apply xrutt_facts.xrutt_bind with pre; last first.
  + by move=> s1 s2 hpre'; apply xrutt.xrutt_Ret; constructor.
  apply wkequiv_iresult with (P:= pre); last by split.
  move=> {hpre hpc}s _ s' [<- hpre] hstep; exists s'.
  + by apply: clear_registers_lprog_lsem1 pp' hstep.
  split => // ?; subst fn.
  by apply: stack_zeroization_proof.step_in_bound hstep.
Qed.

End EXPORT.

Definition cr_cleared lp fn lfd (vm : Vm.t) :=
  crs_of_fn fn <> None ->
  lfd_export lfd ->
  (forall x, x \in cleared_regs crparams lp.(lp_rsp) lfd -> cleared vm x)
  /\ (forall f b, (f, b) \in crp_flags crparams -> vm.[f] = Vbool b).

Definition cr_post lp fn lfd (s1 s2 s1' s2' : estate) :=
  [/\ escs s1' = escs s2'
    , emem s1' = emem s2'
    , evm s1' =[sv_of_list v_var lfd.(lfd_res)] evm s2'
    & cr_cleared lp fn lfd (evm s2') ].

Lemma iclear_registers_lprogP lp lp' fn lfd :
  clear_registers_lprog lp = ok lp' ->
  get_fundef lp.(lp_funcs) fn = Some lfd ->
  wkequiv_io
    (fun s1 s2 => s1 = s2)
    (ilsem_exportcall lp fn)
    (ilsem_exportcall lp' fn)
    (cr_post lp fn lfd).
Proof using hcrparams.
  move=> hcrlp hlfd s _ <-.
  rewrite /ilsem_exportcall hlfd /=.
  have [lfd' hcr hlfd'] := clear_registers_lprog_get_fundef hcrlp hlfd.
  rewrite hlfd' /= 2!bind_ret_l.
  set s1 := (ls_export_initial (escs s) (emem s) (evm s) fn).
  have hpre1: s1 = s1 /\ (lfn s1 = fn -> lpc s1 <= size (lfd_body lfd)) by split.
  have [[? hnone] | [crs [cmd [vars [hcrs hexport hcmd hdisj ?]]]]] :=
    clear_registers_lfdE hcr; subst lfd'.
  + (* Nothing appended. *)
    apply xrutt_facts.xrutt_bind with (fun _ _ => lfd_export lfd).
    + by apply xrutt_iresult; t_xrbindP => ->; exists tt.
    move=> _ _ hexport; apply xrutt_facts.xrutt_bind with eq.
    + have h : get_fundef (lp_funcs lp') fn = Some (map_lfundef (cat^~ [::]) lfd).
      + by rewrite hlfd'; case: (lfd) => > /=; rewrite /map_lfundef /= cats0.
      have := iclear_registers_lprog_lsem hcrlp hlfd h hpre1.
      have heq : (fun s0 : lstate => endpc lp fn s0 && endpc lp' fn s0) =1 endpc lp' fn.
      + move=> s2 /=; rewrite /endpc hlfd hlfd'.
        by have /= -> := orKb _ false.
      rewrite (eq_ilsem lp' s1 heq).
      by apply xrutt_facts.xrutt_weaken => // ?? [].
    move=> r _ <-.
    apply xrutt_facts.xrutt_bind with eq.
    + by apply xrutt_iresult => ? ->; eauto.
    move=> _ _ _; apply xrutt.xrutt_Ret; split => //=.
    by move=> hcrs; case: hnone => [// | /negP].
  (* The command is appended. *)
  apply xrutt_facts.xrutt_bind with eq.
  + rewrite (_ : lfd_export (map_lfundef _ lfd) = lfd_export lfd) // hexport.
    by apply xrutt.xrutt_Ret.
  move=> _ _ _; rewrite {2}/ilsem.
  rewrite (split_while (endpc lp fn)).
  rewrite bind_bind.
  apply xrutt_facts.xrutt_bind with (fun s1' s2' => s1' = s2' /\ ~ endpc lp fn s1').
  + have h1 := iclear_registers_lprog_lsem hcrlp hlfd hlfd' hpre1.
    by apply: xrutt_facts.xrutt_weaken h1.
  have hlin : is_linear_of lp' fn (lfd_body lfd ++ cmd).
  + by rewrite /is_linear_of; eauto.
  move=> s2 _ [<-]; rewrite (endpc_untilpc hlfd) (rwP negP) /untilpc negbK.
  move=> /eqP [? hsz]; subst fn.
  case: allP => hall; last first.
  + rewrite /iresult /= bind_throw; apply xrutt.xrutt_CutL => //.
    by rewrite /core_logics.errcutoff /is_error /subevent /resum /fromErr mid12.
  have [vm'' [hsem' heqvm' hzero hflags]] :=
    hcrp_cmdP hcrparams hcmd hlin (ls := s2) erefl (sym_eq hsz).
  have /= := [elaborate lsem_n_ilsem hsem'].
  rewrite /ilsem => ->.
  rewrite unfold_while /endpc /= eqxx hlfd' /= size_cat eqxx /= !bind_ret_l /=.
  move/disjointP: hdisj => hdisj.
  have hres : disjoint vars (sv_of_list v_var lfd.(lfd_res)).
  + apply/disjointP => x hx hxres; apply: (hdisj x hx).
    rewrite /cr_kept; SvD.fsetdec.
  have -> /= : (all (fun x : var => value_eqb (evm s).[x] vm''.[x]) (Sv.elements callee_saved)).
  + apply /allP => x hx.
    have <- : (lvm s2).[x] = vm''.[x]; last by apply hall.
    apply heqvm' => hx'; apply: (hdisj x hx').
    move/Sv_elemsP: hx; rewrite /cr_kept; SvD.fsetdec.
  rewrite bind_ret_l; apply xrutt.xrutt_Ret; split => //=.
  exact: (eq_ex_disjoint_eq_on heqvm' hres).
Qed.

(* At the return of an export compiled with the pass, every register that the
   pass clears holds 0 on its full width and every flag has its fixed value.
   As for the whole compiler, this holds for runs of the compiled program
   whose source run does not fail. *)
Lemma clear_registers_exportcall_cleared lp lp' fn lfd :
  clear_registers_lprog lp = ok lp' ->
  get_fundef lp.(lp_funcs) fn = Some lfd ->
  wkequiv_io
    (fun s1 s2 => s1 = s2)
    (ilsem_exportcall lp fn)
    (ilsem_exportcall lp' fn)
    (fun _ _ _ s2' => cr_cleared lp fn lfd (evm s2')).
Proof using hcrparams.
  move=> hcrlp hlfd s1 s2 heq.
  apply: xrutt_facts.xrutt_weaken (iclear_registers_lprogP hcrlp hlfd heq) => //.
  by move=> ?? [].
Qed.

(* Same fact, as a property of the compiled program alone. It holds for
   every run of the compiled export that returns, whatever the source does. *)

Notation lutt := (core_logics.lutt (fun _ _ => True) (fun _ _ _ => True)).

Lemma lutt_iresult_error {T} (Q : T -> Prop) (e : error) :
  lutt Q (iresult (Error e) : itree E T).
Proof. by rewrite /iresult /Exception.throw /=; apply core_logics.lutt_Vis => // -[]. Qed.

Section UNARY.

Context (lp' : lprog)
        (fn : funname)
        (lfd : lfundef)
        (cmd : lcmd)
        (hget' : get_fundef (lp_funcs lp') fn = Some (map_lfundef (cat^~ cmd) lfd))
        (hnolbl : all (fun i => is_not_label (li_i i)) cmd).

Lemma eval_jump_bound r s s' :
  eval_jump lp' r s = ok s' ->
  lfn s' = fn ->
  lpc s' <= size (lfd_body lfd).
Proof using hget' hnolbl.
  case: r => fn' lbl; rewrite /eval_jump.
  case hg: get_fundef => [fd|//] /=.
  t_xrbindP=> pc + <- /= ?; subst fn'.
  move: hg; rewrite hget' => -[<-] /=.
  rewrite /find_label find_cat size_cat.
  case hb: has.
  + by case: ifP => // _ [<-]; rewrite has_find in hb.
  by rewrite (hasNfind (not_has_label lbl hnolbl)) ltnn.
Qed.

Lemma step_bound s s' :
  step lp' s = ok s' ->
  (lfn s = fn -> lpc s < size (lfd_body lfd)) ->
  lfn s' = fn -> lpc s' <= size (lfd_body lfd).
Proof using hget' hnolbl.
  rewrite /step /find_instr.
  case hget1 : get_fundef => [lfd1 | //].
  case honth: oseq.onth => [i | //].
  rewrite /eval_instr => + hb.
  case: li_i; t_xrbindP.
  + by move=> *; subst s'; apply: hb; assumption.
  + move=> > _ [[??]?] _; t_xrbindP => *; subst s'.
    by apply: hb; assumption.
  + by move=> [x|] r; t_xrbindP => *; apply: eval_jump_bound; eauto.
  + by move=> *; apply: eval_jump_bound; eauto.
  + by move=> *; subst s'; apply: hb; assumption.
  + by move=> *; subst s'; apply: hb; assumption.
  + by move=> *; apply: eval_jump_bound; eauto.
  + by move=> *; apply: eval_jump_bound; eauto.
  + by move=> *; subst s'; apply: hb; assumption.
  move=> ?? [].
  + by move=> *; apply: eval_jump_bound; eauto.
  by move=> > _ _ [?]; subst s'; apply: hb; assumption.
Qed.

End UNARY.

Lemma clear_registers_exportcall_cleared_all lp lp' fn lfd s :
  clear_registers_lprog lp = ok lp' ->
  get_fundef lp.(lp_funcs) fn = Some lfd ->
  lutt (fun s' => cr_cleared lp fn lfd (evm s')) (ilsem_exportcall lp' fn s).
Proof using hcrparams.
  move=> hcrlp hlfd.
  have [lfd' hcr hlfd'] := clear_registers_lprog_get_fundef hcrlp hlfd.
  rewrite /ilsem_exportcall hlfd' /= bind_ret_l.
  have [[? hnone] | [crs [cmd [vars [hcrs hexport hcmd hdisj ?]]]]] :=
    clear_registers_lfdE hcr; subst lfd'.
  + apply: core_logics.lutt_weaken (core_logics.lutt_true _) => // s' _ hc hex.
    by case: hnone => [// | /negP].
  have hnolbl := hcrparams.(hcrp_cmd_no_lbl) hcmd.
  rewrite (_ : lfd_export (map_lfundef _ lfd) = lfd_export lfd) // hexport /=.
  rewrite bind_ret_l.
  apply: (core_logics.lutt_bind (R := fun s' => cr_cleared lp fn lfd (lvm s'))).
  + rewrite /ilsem (split_while (endpc lp fn)).
    apply: (core_logics.lutt_bind
      (R := fun s1 => lfn s1 = fn /\ lpc s1 = size (lfd_body lfd))).
    + apply: (core_logics.lutt_iter
        (I := fun s1 => lfn s1 = fn -> lpc s1 <= size (lfd_body lfd))) => //.
      move=> s1 hI; rewrite /while_body; case: ifP => hc.
      + rewrite /istep; case hstep: step => [s2|e] /=; last first.
        + apply: (core_logics.lutt_bind (R := fun _ => False)) => //.
          exact: lutt_iresult_error.
        rewrite bind_ret_l; apply core_logics.lutt_Ret => /=.
        apply: (step_bound hlfd' hnolbl hstep) => hfn.
        move/andP: hc => [+ _]; rewrite /endpc hfn eqxx hlfd /=.
        by have := hI hfn; rewrite leq_eqVlt => /orP [/eqP -> | ->]; rewrite ?eqxx.
      apply core_logics.lutt_Ret => /=.
      move: hc; rewrite /endpc hlfd hlfd' /= size_cat.
      case: eqP => // hfn; rewrite -hfn in hI.
      have := hI erefl; rewrite -hfn.
      rewrite leq_eqVlt => /orP [/eqP -> _ | hlt]; first by split.
      by rewrite (ltn_eqF hlt) (ltn_eqF (ltn_addr _ hlt)).
    move=> s1 [hfn hpc].
    have hlin : is_linear_of lp' fn (lfd_body lfd ++ cmd).
    + by rewrite /is_linear_of; eauto.
    have [vm'' [hsem _ hzero hflags]] :=
      hcrp_cmdP hcrparams hcmd hlin hfn hpc.
    have /= := [elaborate lsem_n_ilsem hsem].
    rewrite /ilsem => ->.
    rewrite unfold_while /endpc /= hfn eqxx hlfd' /= size_cat eqxx /=.
    by apply core_logics.lutt_Ret => _ _; split.
  move=> s' hs'; case: allP => _ /=.
  + by rewrite bind_ret_l; apply core_logics.lutt_Ret.
  apply: (core_logics.lutt_bind (R := fun _ => False)) => //.
  exact: lutt_iresult_error.
Qed.

End ITREE.

End CLEAR_REGISTERS.

Lemma h_clear_registers_unsupported :
  h_clear_registers_params clear_registers_unsupported.
Proof. by split. Qed.

End WITH_PARAMS.
