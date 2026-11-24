(* * Shape of the appended commands, for x86-64 *)

(* [ra_passes.sz_cmd_ok] and [ra_passes.cr_cmd_ok] for the stack zeroization
   and register clearing parameters of x86-64. The commands contain only
   operations, labels, and branches to the fresh label of stack
   zeroization.  These are the architecture hypotheses of
   [it_compiler_proof.it_compile_prog_to_asm_ra]. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq.
From mathcomp Require Import word_ssrZ.
Require Import utils compiler_util label expr fexpr linear stack_zeroization clear_registers ra_passes.
Require Import arch_decl arch_extra.
Require Import x86_decl x86_extra x86_instr_decl x86_stack_zeroization x86_params.

Set SsrOldRewriteGoalsOrder.

Lemma all_ok_ra {T} (P : pred T) (s : seq T) : (forall x, P x) -> all P s.
Proof. by move=> h; elim: s => //= x s ->; rewrite h. Qed.

Section X86.

Context {atoI : arch_toIdent}.

Lemma x86_sz_cmd_ok : sz_cmd_ok x86_params.x86_szparams.
Proof.
  move=> szs rspn lbl ws_align ws stk_max cmd vars /=.
  rewrite /x86_stack_zeroization.x86_stack_zero_cmd.
  rewrite /x86_stack_zeroization.x86_stack_zero_loopSCT /x86_stack_zeroization.x86_stack_zero_loop
    /x86_stack_zeroization.x86_stack_zero_unrolled.
  case: szs; case: ifP => _ /= [<- _].
  1-4: by rewrite /sz_instr_ok /= eqxx.
  1-2: rewrite all_map /= all_cat all_map /= andbT.
  1-2: by apply: all_ok_ra.
Qed.

Lemma x86_cr_cmd_ok : cr_cmd_ok x86_params.x86_crparams.
Proof.
  move=> crs xs cmd vars /=; rewrite /x86_params.x86_clear_registers_cmd.
  case: [seq x <- _ | _] => [ | r _] //.
  t_xrbindP => c hc _ <- _.
  rewrite all_map all_cat; apply/andP; split.
  + elim: (x86_params.x86_gp_regs xs) c hc => [ | x l ih] /= c; first by move=> [<-].
    t_xrbindP => i hi c' hc' <- /=; rewrite ih // andbT.
    move: hi; rewrite /x86_params.x86_clear_reg.
    by case: ifP => _; [move=> [<-] | case: ifP => _ // [<-]].
  rewrite all_cat all_map /=; apply/andP; split; first by apply: all_ok_ra.
  rewrite all_cat; apply/andP; split; first by case: x86_params.x86_mmx_regs.
  by case: crs.
Qed.

End X86.
