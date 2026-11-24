(* x86-64 parameters of the boundary checker of boundary_check.v. *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype seq.
Require Import utils arch_decl boundary_check.
Require Import x86_decl x86_instr_decl x86.

(* LFENCE is the speculation barrier. Under -clear-regs-fence, register
   clearing ends every export with it, by [x86_clear_fence] in x86_params.v. *)
Definition x86_is_fence (ai : @asm_i_r _ _ _ _ _ _ _ x86_op_decl) : bool :=
  if ai is AsmOp LFENCE _ then true else false.

(* x86-64 calls with CALL and returns with POPPC, in call style StackDirect,
   so no JMPI is a return. *)
Definition x86_jmpi_ret (_ : @asm_arg _ _ _ _ _ x86_decl) : bool := false.

Definition x86_bcparams : @boundary_check_params _ _ _ _ _ _ x86 :=
  {|
    bcp_jmpi_ret := x86_jmpi_ret;
    bcp_is_fence := x86_is_fence;
    bcp_allow_poppc := true;
  |}.

(* LFENCE, as register clearing emits it, passes the checker's fence test:
   no inputs, no outputs, a semantics that succeeds. *)
Lemma x86_lfence_is_fence_at :
  is_fence_at (asm_d := x86) x86_is_fence (AsmOp LFENCE [::]) = true.
Proof. by vm_compute. Qed.

Lemma x86_is_fence_at_LFENCE ai :
  is_fence_at (asm_d := x86) x86_is_fence ai -> ai = AsmOp LFENCE [::].
Proof.
  rewrite /is_fence_at; case: ai => // o args /andP [].
  case: o => // _ /and5P [_ Hk _ _ _].
  by case: args Hk.
Qed.
