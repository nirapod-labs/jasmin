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
  arm_common
  armv8a_decl
  armv8a_extra
  armv8a_instr_decl
  armv8a_params.
Require Import clear_registers_proof.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)

#[local] Existing Instance withsubword.

Section CLEAR_REGISTERS.

Context {atoI : arch_toIdent} {syscall_state : Type} {sc_sem : syscall_sem syscall_state}.
Context {call_conv : calling_convention} {vinfo : one_varmap.veneer_info}
  {lbll: label_layout}.

Let fl := sv_of_list fst armv8a_clear_flags.

(* [MOVI v.2D, #0] writes 0 in both 64-bit elements, that is, in all 128 bits. *)
Lemma armv8a_VMOVI0 :
  armv8a_VMOVI_semi 0%R = 0%R.
Proof. by apply/eqP; vm_compute. Qed.

Lemma armv8a_clear_regP : cr_zero_spec fl armv8a_clear_reg.
Proof.
  move=> x i; rewrite /armv8a_clear_reg.
  have hnfl : forall ws, vtype x = aword ws -> ~ Sv.In x fl.
  - move=> ws hty /sv_of_listP; rewrite /= !inE.
    by case/orP => [|/orP[|/orP[]]] /eqP ?; subst x.
  case: eqP => hty.
  - move=> [<-]; split; first exact: hnfl hty.
    move=> lp ls; eexists.
    + rewrite /eval_instr /= /exec_sopn /= /armv8a_reg_size truncate_word_u /=.
      by rewrite set_var_truncate //= hty.
    split; last first.
    + by exists U64; split => //; rewrite Vm.setP_eq hty /= wrepr0.
    move=> y hy; rewrite Vm.setP_neq //.
    by apply/eqP => ?; subst y; apply: hy; SvD.fsetdec.
  case: ifP => // /eqP {}hty.
  move=> [<-]; split; first exact: hnfl hty.
  move=> lp ls; eexists.
  - rewrite /eval_instr /= /exec_sopn /= truncate_word_u /=.
    by rewrite set_var_truncate //= hty.
  split; last first.
  - exists armv8a_xreg_size; split => //.
    by rewrite Vm.setP_eq hty /= wrepr0 armv8a_VMOVI0.
  move=> y hy; rewrite Vm.setP_neq //.
  by apply/eqP => ?; subst y; apply: hy; SvD.fsetdec.
Qed.

Lemma armv8a_CMP0 :
  exec_sopn (Oarmv8a (ARMv8A_op CMP default_opts)) [:: @Vword U64 0%R; @Vword U64 0%R]
  = ok [:: Vbool false; Vbool true; Vbool true; Vbool false].
Proof. by rewrite /exec_sopn /= truncate_word_u. Qed.

Lemma armv8a_clear_flagsP vm f b :
  (f, b) \in armv8a_clear_flags -> (set_flags vm armv8a_clear_flags).[f] = Vbool b.
Proof.
  apply: set_flagsP.
  + have -> : map fst armv8a_clear_flags = map to_var [:: NF; ZF; CF; VF ] by [].
    have hinj : injective (to_var : rflag -> var) by move=> ?? h; apply: inj_to_var h.
    by rewrite (map_inj_uniq hinj).
  move=> f' b'; rewrite /armv8a_clear_flags !inE.
  by case/orP => [|/orP[|/orP[]]] /eqP [-> _].
Qed.

Lemma armv8a_clear_registers_cmdP crs xs cmd vars :
  armv8a_clear_registers_cmd crs xs = ok (cmd, vars) ->
  cr_cmd_spec xs armv8a_clear_flags cmd vars.
Proof.
  rewrite /armv8a_clear_registers_cmd.
  case: xs => [//|r rs].
  t_xrbindP=> /eqP hrty cs hcs <- <-.
  apply: (cr_cmd_specI armv8a_clear_regP hcs); last by rewrite /fl; SvD.fsetdec.
  move=> lp fn lc ls hlin hfn hpc /(_ r (mem_head _ _)) [ws [hws hr0]].
  move: hws; rewrite hrty => -[?]; subst ws.
  exists (set_flags (lvm ls) armv8a_clear_flags); split.
  + apply: (lsem_n_eval_lin (n := 0) hlin hfn); first by rewrite addn0.
    + reflexivity.
    + by rewrite /eval_instr /= /get_var hr0 /= armv8a_CMP0 /=.
    case: crs hlin => hlin /=.
    + by rewrite /lnext_pc /= hpc addn1; apply: lsem_n_0.
    apply: (lsem_n_eval_lin (n := 1) hlin) => //.
    + by rewrite /= hpc addn1.
    apply: (lsem_n_eval_lin (n := 2) hlin) => //.
    + by rewrite /= hpc -addn2.
    by rewrite /lnext_pc /= hpc -addn3; apply: lsem_n_0.
  + exact: set_flags_eq_ex.
  exact: armv8a_clear_flagsP.
Qed.

Lemma armv8a_clear_registers_cmd_no_lbl crs xs cmd vars :
  armv8a_clear_registers_cmd crs xs = ok (cmd, vars) ->
  all (fun i => is_not_label (li_i i)) cmd.
Proof.
  rewrite /armv8a_clear_registers_cmd.
  case: xs => [//|r rs].
  t_xrbindP=> _ cs hcs <- _.
  rewrite all_map all_cat; apply/andP; split; last by case: crs.
  elim: (mapM_Forall2 hcs) => // x i xs' cs' + _ ih.
  rewrite /= ih andbT /armv8a_clear_reg.
  by case: eqP => [_ [<-] // | _]; case: eqP => // _ [<-].
Qed.

Lemma armv8a_hcrparams : h_clear_registers_params armv8a_crparams.
Proof.
  split.
  + exact: armv8a_clear_registers_cmd_no_lbl.
  exact: armv8a_clear_registers_cmdP.
Qed.

End CLEAR_REGISTERS.
