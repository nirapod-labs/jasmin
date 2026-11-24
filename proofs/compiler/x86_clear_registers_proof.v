From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat seq eqtype ssralg.
From mathcomp Require Import word_ssrZ.

Require Import
  expr
  fexpr
  label
  linear
  linear_sem
  linear_facts
  psem
  psem_facts.
Require Import
  arch_decl
  arch_extra
  sem_params_of_arch_extra.
Require Import
  x86_decl
  x86_extra
  x86_instr_decl
  x86_params.
Require Import clear_registers_proof.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)

#[local] Existing Instance withsubword.

Section CLEAR_REGISTERS.

Context {atoI : arch_toIdent} {syscall_state : Type} {sc_sem : syscall_sem syscall_state}.
Context {call_conv : calling_convention} {vinfo : one_varmap.veneer_info}
  {lbll: label_layout}.

Let fl := sv_of_list fst x86_clear_flags.

Lemma x86_clear_regP : cr_zero_spec fl x86_clear_reg.
Proof.
  move=> x i; rewrite /x86_clear_reg.
  case: eqP => hty.
  + move=> [<-]; split.
    + move=> /sv_of_listP; rewrite /= !inE.
      by case/orP => [|/orP[|/orP[|/orP[]]]] /eqP ?; subst x.
    move=> lp ls; eexists.
    + rewrite /eval_instr /= /exec_sopn /=.
      by rewrite set_var_truncate //= hty.
    split; last first.
    + by exists U64; split => //; rewrite Vm.setP_eq hty.
    move=> y hy.
    have hneq : forall z, Sv.In z (Sv.add x fl) -> z != y
      by move=> z hz; apply/eqP => ?; subst z.
    by rewrite !Vm.setP_neq //; apply: hneq; rewrite /fl /sv_of_list /=;
      SvD.fsetdec.
  case: eqP => hty' //.
  move=> [<-]; split.
  + move=> /sv_of_listP; rewrite /= !inE.
    by case/orP => [|/orP[|/orP[|/orP[]]]] /eqP ?; subst x.
  move=> lp ls; eexists.
  + rewrite /eval_instr /= /exec_sopn /=.
    by rewrite set_var_truncate //= hty'.
  split; last first.
  + by exists U256; split => //; rewrite Vm.setP_eq hty'.
  move=> y hy; rewrite Vm.setP_neq //.
  by apply/eqP => ?; subst y; apply: hy; SvD.fsetdec.
Qed.

Lemma x86_CMP0 :
  exec_sopn (Ox86 (CMP U64)) [:: @Vword U64 0%R; @Vword U64 0%R]
  = ok [:: Vbool false; Vbool false; Vbool false; Vbool true; Vbool true].
Proof. by rewrite /exec_sopn /= truncate_word_u. Qed.

Lemma x86_clear_flags_bool f b : (f, b) \in x86_clear_flags -> vtype f = abool.
Proof.
  rewrite /x86_clear_flags !inE.
  by case/orP => [|/orP[|/orP[|/orP[]]]] /eqP [-> _].
Qed.

Lemma x86_clear_flagsP vm f b :
  (f, b) \in x86_clear_flags -> (set_flags vm x86_clear_flags).[f] = Vbool b.
Proof.
  apply: set_flagsP; last exact: x86_clear_flags_bool.
  have -> : map fst x86_clear_flags = map to_var [:: OF; CF; SF; PF; ZF ] by [].
  have hinj : injective (to_var : rflag -> var) by move=> ?? h; apply: inj_to_var h.
  by rewrite (map_inj_uniq hinj).
Qed.

Lemma x86_clear_regxP lp r x ls :
  vtype x = aword U64 ->
  (lvm ls).[r] = @Vword U64 0%R ->
  eval_instr lp (MkLI dummy_instr_info (x86_clear_regx r x)) ls
  = ok (lnext_pc (lset_vm ls (lvm ls).[x <- @Vword U64 0%R])).
Proof.
  move=> hty hr.
  rewrite /eval_instr /= /get_var hr /= /exec_sopn /= truncate_word_u /=.
  by rewrite set_var_truncate //= hty.
Qed.

Lemma x86_clear_regxsP lp fn r ms lc lc' (ls : lstate) :
  (forall x, x \in ms -> vtype x = aword U64 /\ x != r) ->
  is_linear_of lp fn
    (lc ++ map (MkLI dummy_instr_info) (map (x86_clear_regx r) ms) ++ lc') ->
  lfn ls = fn ->
  lpc ls = size lc ->
  (lvm ls).[r] = @Vword U64 0%R ->
  exists vm',
    [/\ lsem_n lp (endpc lp fn) ls (setpc (lset_vm ls vm') (size lc + size ms))
      , lvm ls =[\ sv_of_list id ms ] vm'
      , vm'.[r] = @Vword U64 0%R
      & forall x, x \in ms -> vm'.[x] = @Vword U64 0%R ].
Proof.
  elim: ms lc ls => [|x ms ih] lc ls hms hlin hfn hpc hr.
  + exists (lvm ls); split => //.
    rewrite addn0 -hpc.
    by case: ls {hlin hfn hpc hr} => *; apply: lsem_n_0.
  have [hx hxr] := hms x (mem_head _ _).
  have hms' : forall y, y \in ms -> vtype y = aword U64 /\ y != r.
  + by move=> y hy; apply: hms; rewrite in_cons hy orbT.
  set vm1 := (lvm ls).[x <- @Vword U64 0%R].
  have hev := x86_clear_regxP lp hx hr.
  have hlin' :
    is_linear_of lp fn
      ((lc ++ [:: MkLI dummy_instr_info (x86_clear_regx r x)])
        ++ map (MkLI dummy_instr_info) (map (x86_clear_regx r) ms) ++ lc').
  + by rewrite -catA.
  have hr1 : vm1.[r] = @Vword U64 0%R by rewrite /vm1 Vm.setP_neq.
  have [|vm2 [hsem2 heq2 hr2 hms2]] :=
    ih _ (lnext_pc (lset_vm ls vm1)) hms' hlin' hfn _ hr1.
  + by rewrite /= hpc size_cat addn1.
  exists vm2; split => //.
  + apply: (lsem_n_eval_lin (n := 0) hlin hfn) => //.
    * by rewrite addn0.
    * exact: hev.
    by move: hsem2; rewrite /= size_cat /= addn1 addSnnS.
  + apply: (eq_exT (vm2 := vm1)).
    * apply: (eq_exI (s2 := Sv.singleton x)).
      + by rewrite sv_of_list_cons; SvD.fsetdec.
      move=> y hy; rewrite /vm1 Vm.setP_neq //.
      by apply/eqP => ?; subst y; apply: hy; SvD.fsetdec.
    by apply: eq_exI heq2; rewrite sv_of_list_cons; SvD.fsetdec.
  move=> y; rewrite in_cons => /orP [/eqP -> | hy]; last exact: hms2.
  case hxin: (x \in ms); first exact: hms2.
  rewrite -(heq2 x) /=; first by rewrite /vm1 Vm.setP_eq hx.
  by move=> /sv_of_listP; rewrite map_id hxin.
Qed.

(* End of the command, EMMS if some MMX register is cleared, then the
   comparison and the barrier. *)
Lemma x86_clear_tailP lp fn crs r (ms : seq var) lc (ls : lstate) :
  is_linear_of lp fn
    (lc ++ map (MkLI dummy_instr_info)
             ((if ms is [::] then [::] else [:: x86_emms ])
                ++ x86_clear_cmp r :: x86_clear_fence crs)) ->
  lfn ls = fn ->
  lpc ls = size lc ->
  (lvm ls).[r] = @Vword U64 0%R ->
  lsem_n lp (endpc lp fn) ls
    (setpc (lset_vm ls (set_flags (lvm ls) x86_clear_flags))
       (size lc + size ((if ms is [::] then [::] else [:: x86_emms ])
                          ++ x86_clear_cmp r :: x86_clear_fence crs))).
Proof.
  move=> hlin hfn hpc hr.
  case: ms hlin => [|_ _] /= hlin.
  + apply: (lsem_n_eval_lin (n := 0) hlin hfn); first by rewrite addn0.
    * reflexivity.
    * by rewrite /eval_instr /= /get_var hr /= x86_CMP0 /=.
    case: crs hlin => hlin /=.
    * by rewrite /lnext_pc /= hpc addn1; apply: lsem_n_0.
    apply: (lsem_n_eval_lin (n := 1) hlin) => //.
    * by rewrite /= hpc addn1.
    by rewrite /lnext_pc /= hpc -addn2; apply: lsem_n_0.
  apply: (lsem_n_eval_lin (n := 0) hlin hfn) => //.
  + by rewrite addn0.
  apply: (lsem_n_eval_lin (n := 1) hlin) => //.
  + by rewrite /= hpc addn1.
  + by rewrite /eval_instr /= /get_var hr /= x86_CMP0 /=.
  case: crs hlin => hlin /=.
  + by rewrite /lnext_pc /= hpc -addn2; apply: lsem_n_0.
  apply: (lsem_n_eval_lin (n := 2) hlin) => //.
  + by rewrite /= hpc -addn2.
  by rewrite /lnext_pc /= hpc -addn3; apply: lsem_n_0.
Qed.

Lemma x86_clear_registers_cmdP crs xs cmd vars :
  x86_clear_registers_cmd crs xs = ok (cmd, vars) ->
  cr_cmd_spec xs x86_clear_flags cmd vars.
Proof.
  rewrite /x86_clear_registers_cmd.
  case hr: [seq _ <- _ | _] => [//|r rs].
  t_xrbindP=> cs hcs hmms <- <-.
  have : r \in [seq x <- x86_gp_regs xs | vtype x == aword U64 ].
  + by rewrite hr mem_head.
  rewrite mem_filter => /andP [/eqP hrty hrin].
  have hrr : ~~ is_regx r.
  + by move: hrin; rewrite /x86_gp_regs mem_filter => /andP [? _].
  have hms : forall x, x \in x86_mmx_regs xs -> vtype x = aword U64 /\ x != r.
  + move=> x hx; split; first by move/allP: hmms => /(_ x hx) /eqP.
    apply/eqP => ?; subst x.
    by move: hx; rewrite /x86_mmx_regs mem_filter (negbTE hrr).
  have hsub : {subset xs <= x86_gp_regs xs ++ x86_mmx_regs xs}.
  + move=> x hx.
    by rewrite mem_cat /x86_gp_regs /x86_mmx_regs !mem_filter hx !andbT; case: is_regx.
  apply: (cr_cmd_spec_subset hsub).
  apply: (cr_cmd_specI_tl x86_clear_regP hcs); last first.
  + move=> y /Sv.union_spec [/sv_of_listP | hy]; last first.
    * by apply/Sv.union_spec; right; move: hy; rewrite /fl.
    rewrite map_id mem_cat /x86_gp_regs /x86_mmx_regs !mem_filter.
    by move=> /orP [] /andP [_ hy]; apply/Sv.union_spec; left;
      apply/sv_of_listP; rewrite map_id.
  move=> lp fn lc ls hlin hfn hpc hcl.
  have [ws [hws hr0]] := hcl r hrin.
  move: hws; rewrite hrty => -[?]; subst ws.
  move: hlin; rewrite map_cat => hlin.
  have [vm1 [hsem1 heq1 hr1 hms1]] := x86_clear_regxsP hms hlin hfn hpc hr0.
  set ms := x86_mmx_regs xs in hms hlin hsem1 heq1 hms1 *.
  exists (set_flags vm1 x86_clear_flags); split.
  + apply: (lsem_n_trans hsem1).
    rewrite size_cat size_map addnA.
    have hlin1 :
      is_linear_of lp fn
        ((lc ++ map (MkLI dummy_instr_info) (map (x86_clear_regx r) ms))
          ++ map (MkLI dummy_instr_info)
               ((if ms is [::] then [::] else [:: x86_emms ])
                  ++ x86_clear_cmp r :: x86_clear_fence crs)).
    + by rewrite -catA.
    have := x86_clear_tailP (ls := setpc (lset_vm ls vm1) (size lc + size ms)) hlin1 hfn.
    by rewrite /= size_cat !size_map => /(_ erefl hr1).
  + apply: (eq_exT (vm2 := vm1)).
    * by apply: eq_exI heq1; SvD.fsetdec.
    apply: (eq_exI _ (@set_flags_eq_ex vm1 x86_clear_flags)).
    by rewrite /fl; SvD.fsetdec.
  + move=> y hy; have [hyty _] := hms y hy.
    rewrite /cleared -(@set_flags_eq_ex vm1 x86_clear_flags y).
    * by exists U64; rewrite hms1.
    move=> /sv_of_listP /mapP [[f b] /x86_clear_flags_bool hf /= ?]; subst y.
    by rewrite hf in hyty.
  exact: x86_clear_flagsP.
Qed.

Lemma x86_clear_registers_cmd_no_lbl crs xs cmd vars :
  x86_clear_registers_cmd crs xs = ok (cmd, vars) ->
  all (fun i => is_not_label (li_i i)) cmd.
Proof.
  rewrite /x86_clear_registers_cmd.
  case: [seq _ <- _ | _] => [//|r rs].
  t_xrbindP=> cs hcs _ <- _.
  rewrite all_map !all_cat; apply/andP; split.
  + elim: (mapM_Forall2 hcs) => // x i xs' cs' + _ ih.
    rewrite /= ih andbT /x86_clear_reg.
    by case: eqP => _; [move=> [<-] | case: eqP => _ // [<-]].
  rewrite all_map; apply/andP; split; first by apply/allP => ? _ /=.
  by case: (x86_mmx_regs xs) => [|??]; case: crs.
Qed.

Lemma x86_hcrparams : h_clear_registers_params x86_crparams.
Proof.
  split.
  + exact: x86_clear_registers_cmd_no_lbl.
  exact: x86_clear_registers_cmdP.
Qed.

End CLEAR_REGISTERS.
