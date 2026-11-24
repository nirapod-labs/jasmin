(* * Shape of the appended commands, for ARMv8-A *)

(* [ra_passes.sz_cmd_ok] and [ra_passes.cr_cmd_ok] for the stack zeroization
   and register clearing parameters of ARMv8-A, as in ra_x86.v. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq.
From mathcomp Require Import word_ssrZ.
Require Import utils compiler_util label expr fexpr linear stack_zeroization clear_registers ra_passes.
Require Import arch_decl arch_extra.
Require Import armv8a_decl armv8a_extra armv8a_instr_decl armv8a_stack_zeroization armv8a_params.

Set SsrOldRewriteGoalsOrder.

Section ARMV8A.

Lemma all_ok_ra {T} (P : pred T) (s : seq T) : (forall x, P x) -> all P s.
Proof. by move=> h; elim: s => //= x s ->; rewrite h. Qed.


Context {atoI : arch_toIdent}.

Lemma armv8a_sz_cmd_ok : sz_cmd_ok armv8a_params.armv8a_szparams.
Proof.
  move=> szs rspn lbl ws_align ws stk_max cmd vars /=.
  rewrite /armv8a_stack_zeroization.stack_zeroization_cmd; t_xrbindP => _.
  have hstore : forall off, sz_instr_ok lbl (MkLI dummy_instr_info
                  (armv8a_stack_zeroization.store_zero (vid rspn) ws off)).
  + by move=> off; rewrite /armv8a_stack_zeroization.store_zero; case: store_mn_of_wsize.
  case: szs => // -[<- _].
  + rewrite /armv8a_stack_zeroization.stack_zero_loop !all_cat.
    rewrite /armv8a_stack_zeroization.sz_init all_map /=.
    by rewrite hstore /sz_instr_ok /= eqxx.
  rewrite /armv8a_stack_zeroization.stack_zero_unrolled !all_cat.
  rewrite /armv8a_stack_zeroization.sz_init all_map /=.
  rewrite /armv8a_stack_zeroization.sz_unrolled all_map andbT.
  by apply/allP => x _; apply: hstore.
Qed.

Lemma armv8a_cr_cmd_ok : cr_cmd_ok armv8a_params.armv8a_crparams.
Proof.
  move=> crs xs cmd vars /=; rewrite /armv8a_params.armv8a_clear_registers_cmd.
  case: xs => [ | r xs] //.
  t_xrbindP => _ c hc <- _.
  rewrite all_map all_cat; apply/andP; split.
  + elim: (r :: xs) c hc => [ | x l ih] /= c; first by move=> [<-].
    t_xrbindP => i hi c' hc' <- /=; rewrite ih // andbT.
    move: hi; rewrite /armv8a_params.armv8a_clear_reg.
    by case: ifP => _; [move=> [<-] | case: ifP => _ // [<-]].
  by case: crs.
Qed.

End ARMV8A.
