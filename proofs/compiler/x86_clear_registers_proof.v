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

Lemma eq_ex_fl_set (vm : Vm.t) x v :
  Sv.In x fl -> vm =[\ fl ] vm.[x <- v].
Proof. by move=> hx y hy; rewrite Vm.setP_neq //; apply/eqP => ?; subst y. Qed.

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

Lemma x86_clear_flagsP vm f b :
  (f, b) \in x86_clear_flags -> (set_flags vm x86_clear_flags).[f] = Vbool b.
Proof.
  apply: set_flagsP.
  + have -> : map fst x86_clear_flags = map to_var [:: OF; CF; SF; PF; ZF ] by [].
    have hinj : injective (to_var : rflag -> var) by move=> ?? h; apply: inj_to_var h.
    by rewrite (map_inj_uniq hinj).
  move=> f' b'; rewrite /x86_clear_flags !inE.
  by case/orP => [|/orP[|/orP[|/orP[]]]] /eqP [-> _].
Qed.

Lemma x86_clear_registers_cmdP crs xs cmd vars :
  x86_clear_registers_cmd crs xs = ok (cmd, vars) ->
  cr_cmd_spec xs x86_clear_flags cmd vars.
Proof.
  rewrite /x86_clear_registers_cmd.
  case hr: [seq _ <- _ | _] => [//|r rs].
  t_xrbindP=> cs hcs <- <-.
  have : r \in [seq x <- xs | vtype x == aword U64 ] by rewrite hr mem_head.
  rewrite mem_filter => /andP [/eqP hrty hrin].
  apply: (cr_cmd_specI x86_clear_regP hcs); last by rewrite /fl; SvD.fsetdec.
  move=> lp fn lc ls hlin hfn hpc /(_ r hrin) [ws [hws hr0]].
  move: hws; rewrite hrty => -[?]; subst ws.
  exists (set_flags (lvm ls) x86_clear_flags); split.
  + apply: (lsem_n_eval_lin (n := 0) hlin hfn); first by rewrite addn0.
    + reflexivity.
    + by rewrite /eval_instr /= /get_var hr0 /= x86_CMP0 /=.
    case: crs hlin => hlin /=.
    + by rewrite /lnext_pc /= hpc addn1; apply: lsem_n_0.
    apply: (lsem_n_eval_lin (n := 1) hlin) => //.
    + by rewrite /= hpc addn1.
    by rewrite /lnext_pc /= hpc -addn2; apply: lsem_n_0.
  + exact: set_flags_eq_ex.
  exact: x86_clear_flagsP.
Qed.

Lemma x86_clear_registers_cmd_no_ext_lbl crs xs cmd vars :
  x86_clear_registers_cmd crs xs = ok (cmd, vars) ->
  label_in_lcmd cmd = [::].
Proof.
  rewrite /x86_clear_registers_cmd.
  case: [seq _ <- _ | _] => [//|r rs].
  t_xrbindP=> cs hcs <- _.
  apply: label_in_lcmd_not_label.
  rewrite all_cat; apply/andP; split; last by case: crs.
  elim: (mapM_Forall2 hcs) => // x i xs' cs' + _ ih.
  rewrite /= ih andbT /x86_clear_reg.
  by case: eqP => _; [move=> [<-] | case: eqP => _ // [<-]].
Qed.

Lemma x86_hcrparams : h_clear_registers_params x86_crparams.
Proof.
  split.
  + exact: x86_clear_registers_cmd_no_ext_lbl.
  exact: x86_clear_registers_cmdP.
Qed.

End CLEAR_REGISTERS.
