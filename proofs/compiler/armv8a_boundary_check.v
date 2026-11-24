(* ARMv8-A parameters of the boundary checker of boundary_check.v. *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype seq.
Require Import utils arch_decl boundary_check.
Require Import armv8a_decl armv8a_instr_decl armv8a.

(* ISB is the speculation barrier. Under -clear-regs-fence, register clearing
   ends every export with two instructions, DSB SY then ISB, by
   [armv8a_clear_registers_cmd] in armv8a_params.v. ISB comes last. For
   the checker, DSB is an ordinary instruction. *)
Definition armv8a_is_fence
    (ai : @asm_i_r _ _ _ _ _ _ _ armv8a_op_decl) : bool :=
  if ai is AsmOp (ARMv8A_op ISB _) _ then true else false.

(* A subroutine returns with JMPI (Reg R30), printed as ret, since the call
   style is ByReg, return address in R30. The checker rejects any other JMPI. *)
Definition armv8a_jmpi_ret (a : @asm_arg _ _ _ _ _ armv8a_decl) : bool :=
  a == Reg R30.

(* POPPC never occurs on ARMv8-A. A subroutine that keeps its return
   address on the stack reloads it into R30 and returns with JMPI. The
   checker rejects POPPC. *)
Definition armv8a_bcparams : @boundary_check_params _ _ _ _ _ _ armv8a :=
  {|
    bcp_jmpi_ret := armv8a_jmpi_ret;
    bcp_is_fence := armv8a_is_fence;
    bcp_allow_poppc := false;
  |}.

(* ISB, with any options, passes the checker's fence test: no inputs, no
   outputs, a semantics that succeeds. Register clearing emits it with
   [default_opts]. *)
Lemma armv8a_isb_is_fence_at opts :
  is_fence_at (asm_d := armv8a) armv8a_is_fence (AsmOp (ARMv8A_op ISB opts) [::]) = true.
Proof. by []. Qed.

Lemma armv8a_is_fence_at_ISB ai :
  is_fence_at (asm_d := armv8a) armv8a_is_fence ai ->
  exists opts, ai = AsmOp (ARMv8A_op ISB opts) [::].
Proof.
  rewrite /is_fence_at; case: ai => // -[] mn opts args /andP [].
  case: mn => // _ /and5P [_ Hk _ _ _].
  by case: args Hk => // _; exists opts.
Qed.
