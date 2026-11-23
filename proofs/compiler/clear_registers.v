(* Clear caller-saved registers before returning from export functions. *)

(* This pass appends a command to the end of the linear body of each
   selected export function, hence after stack zeroization. This command sets
   every caller-saved register that holds no result to zero, then sets flags
   to fixed values and, depending on the strategy, ends with a speculation
   barrier.

   Parameters:
   - [crp_regs] lists registers to consider. The pass removes callee-saved
     registers, the stack pointer and result registers.
   - [crp_flags] lists flags and their values after the command, for the
     proof.
   - [crp_cmd : clear_registers_strategy -> seq var -> cexec (lcmd * Sv.t)]
     gives linear code that clears a given list of registers, and the set of
     variables that it writes. *)

From mathcomp Require Import ssreflect ssrfun ssrbool seq eqtype.

Require Import
  expr
  linear
  utils.
Require Import compiler_util linear_util.
Require Import one_varmap.

Module E.

  Definition pass : string := "clear registers".

  Definition error msg : pp_error_loc :=
    {|
      pel_msg := msg;
      pel_fn := None;
      pel_fi := None;
      pel_ii := None;
      pel_vi := None;
      pel_pass := Some pass;
      pel_internal := true;
    |}.

  Definition not_supported : pp_error_loc :=
    {|
      pel_msg := pp_s "register clearing is not supported on this architecture";
      pel_fn := None;
      pel_fi := None;
      pel_ii := None;
      pel_vi := None;
      pel_pass := Some pass;
      pel_internal := false;
    |}.

End E.

Variant clear_registers_strategy :=
| CRSregs       (* clear registers and flags *)
| CRSregs_fence (* same, followed by a speculation barrier *)
.

(* -------------------------------------------------------------------- *)
(* Architecture-specific parameters. *)
Record clear_registers_params {asm_op : Type} {asmop : asmOp asm_op} :=
  {
    crp_regs : seq var;
      (* registers to clear unless callee-saved or results *)
    crp_flags : seq (var * bool);
      (* flags and their values after the command *)
    crp_cmd :
      clear_registers_strategy ->
      seq var ->                 (* registers to clear *)
      cexec (lcmd * Sv.t);
        (* command and set of written variables *)
  }.

(* For architectures that do not implement the pass. *)
Definition clear_registers_unsupported {asm_op : Type} {asmop : asmOp asm_op}
  : clear_registers_params :=
  {|
    crp_regs := [::];
    crp_flags := [::];
    crp_cmd := fun _ _ => Error E.not_supported;
  |}.

Section CLEAR_REGISTERS.

Context
  {pd: PointerData}
  {asm_op : Type} {asmop: asmOp asm_op}
  {ovmi : one_varmap_info}
  (crparams : clear_registers_params)
  (crs_of_fn : funname -> option clear_registers_strategy).

(* Registers that must keep their value at the return of [lfd]. *)
Definition cr_kept (rspn : Ident.ident) (lfd : lfundef) : Sv.t :=
  Sv.add (vid rspn) (Sv.union callee_saved (sv_of_list v_var lfd.(lfd_res))).

Definition cleared_regs (rspn : Ident.ident) (lfd : lfundef) : seq var :=
  [seq x <- crp_regs crparams | ~~ Sv.mem x (cr_kept rspn lfd) ].

Definition clear_registers_lfd_body rspn lfd crs : cexec lfundef :=
  Let: (cmd, vars) := crp_cmd crparams crs (cleared_regs rspn lfd) in
  Let _ :=
    assert (disjoint vars (cr_kept rspn lfd))
           (E.error
             (pp_box
               [:: pp_s "The register clearing code modified registers that";
                   pp_s "should be unchanged per the calling conventions"]))
  in
  ok (map_lfundef (fun c => c ++ cmd) lfd).

Definition clear_registers_lfd rspn fn (lfd : lfundef) : cexec lfundef :=
  if crs_of_fn fn is Some crs then
    if lfd_export lfd then clear_registers_lfd_body rspn lfd crs
    else ok lfd
  else ok lfd.

Definition clear_registers_lprog (lp : lprog) : cexec lprog :=
  Let lp_funs := map_cflprog_name (clear_registers_lfd lp.(lp_rsp)) lp.(lp_funcs) in
  ok
    {|
      lp_rip := lp_rip lp;
      lp_rsp := lp_rsp lp;
      lp_globs := lp_globs lp;
      lp_glob_names := lp_glob_names lp;
      lp_funcs := lp_funs;
    |}.

End CLEAR_REGISTERS.
