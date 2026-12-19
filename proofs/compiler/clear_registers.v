(* Clear caller-saved registers before returning from export functions. *)

(* This pass appends a command to the end of the linear body of each
   selected export function, hence after stack zeroization. This command sets
   every caller-saved register that holds no result to zero, then sets flags
   to fixed values and, depending on the strategy, ends with a speculation
   barrier.

   Parameters:
   - [crp_regs] lists registers to consider. The pass removes callee-saved
     registers, the stack pointer and result registers.
   - [crp_regs_if_written]: registers to consider only if the code of the
     export, or of a function it calls, may write them (MMX registers on
     x86-64), with the same removals;
   - [crp_flags] lists flags and their values after the command, for the
     proof.
   - [crp_cmd : clear_registers_strategy -> seq var -> cexec (lcmd * Sv.t)]
     gives linear code that clears a given list of registers, and the set of
     variables that it writes. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat seq eqtype.

Require Import
  expr
  fexpr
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
    crp_regs_if_written : seq var;
      (* registers to clear, under the same condition, only if code of the
         export or of a function it calls may write them *)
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
    crp_regs_if_written := [::];
    crp_flags := [::];
    crp_cmd := fun _ _ => Error E.not_supported;
  |}.

(* -------------------------------------------------------------------- *)
(* Registers that an export's code may write. *)

Section WRITTEN.

Context
  {pd: PointerData}
  {asm_op : Type} {asmop: asmOp asm_op}
  {ovmi : one_varmap_info}.

(* Variables that [i] writes as a destination. A system call is C code. It
   destroys registers, by [syscall_kill], but leaves no value of Jasmin code
   in them, so only its results count. *)
Definition linstr_written (i : linstr_r) : Sv.t :=
  match i with
  | Lopn xs _ _ =>
      foldr (fun x s => if x is LLvar y then Sv.add (v_var y) s else s) Sv.empty xs
  | Lsyscall o => sv_of_list id (syscall_sig o).(scs_vout)
  | Lcall (Some ra) _ => Sv.singleton (v_var ra)
  | LstoreLabel x _ => Sv.singleton x
  | _ => Sv.empty
  end.

Definition lcmd_written (c : lcmd) : Sv.t :=
  foldr (fun i s => Sv.union (linstr_written (li_i i)) s) Sv.empty c.

(* Functions that [c] calls or jumps to. An indirect jump, [Ligoto], is a
   return to the caller, whose code is already taken into account. *)
Definition lcmd_callees (c : lcmd) : seq funname :=
  pmap
    (fun i =>
       match li_i i with
       | Lcall _ (f, _) | Lgoto (f, _) => Some f
       | _ => None
       end)
    c.

Context (unknown : Sv.t) (lp : lprog) (root : funname).

(* Functions whose code is taken into account: [root] and local functions.
   The front end inlines an export called from Jasmin code, so no call
   reaches one. A reached export would count as unknown code. *)
Definition cr_known (f : funname) : bool :=
  if get_fundef lp.(lp_funcs) f is Some fd then (f == root) || ~~ lfd_export fd
  else false.

Definition cr_callees (f : funname) : seq funname :=
  if cr_known f then
    if get_fundef lp.(lp_funcs) f is Some fd then lcmd_callees fd.(lfd_body)
    else [::]
  else [::].

(* Functions reachable from [fs] in at most [n] steps. [n] is the number of
   functions, enough to reach every function reachable from [root]. *)
Fixpoint cr_reach_aux (n : nat) (fs : seq funname) : seq funname :=
  if n is S m then
    let gs := undup (fs ++ flatten (map cr_callees fs)) in
    if size gs == size fs then fs else cr_reach_aux m gs
  else fs.

Definition cr_reach : seq funname :=
  cr_reach_aux (S (size lp.(lp_funcs))) [:: root].

(* Variables that the code of [f] may write. Unknown code may write any
   register of [unknown]. *)
Definition cr_fn_written (f : funname) : Sv.t :=
  if cr_known f then
    if get_fundef lp.(lp_funcs) f is Some fd then lcmd_written fd.(lfd_body)
    else unknown
  else unknown.

(* Variables that the code of [root], or of a function it calls, may
   write. *)
Definition cr_written : Sv.t :=
  foldr (fun f s => Sv.union (cr_fn_written f) s) Sv.empty cr_reach.

End WRITTEN.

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

(* Registers of [crp_regs_if_written] that the pass clears in [fn], those
   that its code, or code of a function it calls, may write. *)
Definition cleared_written_regs (lp : lprog) (fn : funname) (lfd : lfundef)
  : seq var :=
  let w :=
    cr_written (sv_of_list id (crp_regs_if_written crparams)) lp fn
  in
  [seq x <- crp_regs_if_written crparams
     | Sv.mem x w && ~~ Sv.mem x (cr_kept lp.(lp_rsp) lfd) ].

Definition cleared_regs (lp : lprog) (fn : funname) (lfd : lfundef) : seq var :=
  [seq x <- crp_regs crparams | ~~ Sv.mem x (cr_kept lp.(lp_rsp) lfd) ]
  ++ cleared_written_regs lp fn lfd.

Definition clear_registers_lfd_body lp fn lfd crs : cexec lfundef :=
  let xs := cleared_regs lp fn lfd in
  Let: (cmd, vars) := crp_cmd crparams crs xs in
  Let _ :=
    assert (disjoint vars (cr_kept lp.(lp_rsp) lfd))
           (E.error
             (pp_box
               [:: pp_s "The register clearing code modified registers that";
                   pp_s "should be unchanged per the calling conventions"]))
  in
  (* The command must leave the analysis of [lp] unchanged. *)
  Let _ :=
    assert (nilp (lcmd_callees cmd))
           (E.error (pp_s "The register clearing code calls a function"))
  in
  Let _ :=
    assert
      (all (fun x => ~~ Sv.mem x (lcmd_written cmd) || (x \in xs))
         (crp_regs_if_written crparams))
      (E.error
        (pp_box
          [:: pp_s "The register clearing code writes registers that";
              pp_s "it does not clear"]))
  in
  ok (map_lfundef (fun c => c ++ cmd) lfd).

Definition clear_registers_lfd lp fn (lfd : lfundef) : cexec lfundef :=
  if crs_of_fn fn is Some crs then
    if lfd_export lfd then clear_registers_lfd_body lp fn lfd crs
    else ok lfd
  else ok lfd.

Definition clear_registers_lprog (lp : lprog) : cexec lprog :=
  Let lp_funs := map_cflprog_name (clear_registers_lfd lp) lp.(lp_funcs) in
  ok
    {|
      lp_rip := lp_rip lp;
      lp_rsp := lp_rsp lp;
      lp_globs := lp_globs lp;
      lp_glob_names := lp_glob_names lp;
      lp_funcs := lp_funs;
    |}.

End CLEAR_REGISTERS.
