(* A structure checker for export functions of an assembly program.

   [check_export p jmpi_ret is_fence before_fence allow_poppc fn cap] checks
   the code of export [fn] of [p] and of every function that [fn] reaches by
   CALL or JAL. If it returns true, then:
   - Every jump stays in its function, and every jump or branch targets a
     label of its function that an instruction of the body follows.
   - Every call goes to the entry label of a non-export function of lower
     height in the call graph, so there is no recursion, and returns to the
     label after the call.
   - [fn] has height at most [cap] in the call graph.
   - Only subroutines return, by POPPC or by JMPI on an argument that
     [jmpi_ret] accepts. No other indirect jump and no SysCall occur.
   - The body of [fn] ends with a speculation barrier, by [is_fence_at], and
     [before_fence] accepts the instructions before it, by [last_fence].
   - In [fn] and in every function that it reaches, [before_fence] accepts
     the instructions before each speculation barrier, by
     [check_export_before_fence].
   - Every Jcc of [p] has its label, and [p] has a small label domain,
     [small_dom].
   Its soundness theorem, proved outside this tree about these definitions,
   states that these conditions give the structural hypotheses of a
   speculative constant-time theorem at the boundary of the export.

   Architecture parameters:
   - [jmpi_ret] is the argument of the JMPI that the printer emits as a
     return. It is [Reg R30] on ARMv8-A, and x86-64 has none.
   - [is_fence] is the speculation barrier, or its last instruction, LFENCE
     on x86-64 and ISB on ARMv8-A.
   - [before_fence] gives the instructions that must precede a fence. x86-64
     needs none. ARMv8-A needs DSB SY, so that every ISB of a checked function
     comes right after DSB SY, and an export ends with DSB SY then ISB.
   - [allow_poppc] allows POPPC, true on x86-64 and false on ARMv8-A.
   x86_boundary_check.v and armv8a_boundary_check.v give their values.

   jasminc -check-boundary <cap> runs [check_export] on every export after
   assembly generation. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq.
From Stdlib Require Import ZArith.
Require Import utils oseq word var memory_model low_memory label arch_decl
  arch_sem values.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section PARAMS.

Context `{asm_d : asm}.

Record boundary_check_params := {
  bcp_jmpi_ret : asm_arg -> bool;
  bcp_is_fence : asm_i_r -> bool;
  bcp_before_fence : asm_code -> bool;
  bcp_allow_poppc : bool;
}.

End PARAMS.

Section CHECK.

Context `{asm_d : asm}.

Variable p : asm_prog.
Variable jmpi_ret : asm_arg -> bool.
Variable is_fence : asm_i_r -> bool.
Variable before_fence : asm_code -> bool.
Variable allow_poppc : bool.

Local Notation funs := (asm_funcs p).
Local Notation labels := (label_in_asm_prog p).

(* ---- Fence -------------------------------------------------------------- *)

(* Descriptor of an operation with no inputs, no outputs and a semantics
   that succeeds. Its assembly step only moves to the next instruction.
   LFENCE and ISB satisfy it. *)
Definition fence_desc_ok (o : asm_op_t') (args : asm_args) : bool :=
  let d := instr_desc_op o in
  [&& id_valid d, check_i_args_kinds (id_args_kinds d) args,
      size (id_in d) == 0, size (id_out d) == 0
    & is_ok (values.app_sopn _ (id_semi (sm := partial) d) [::])].

Definition is_fence_at (ai : asm_i_r) : bool :=
  is_fence ai && (if ai is AsmOp o args then fence_desc_ok o args else false).

(* ---- Call graph ---------------------------------------------------------- *)

Definition call_fun (ai : asm_i) : option funname :=
  match asmi_i ai with
  | CALL (g, _) | JAL _ (g, _) => Some g
  | _ => None
  end.

Definition callees (f : funname) : seq funname :=
  if get_fundef funs f is Some fd then pmap call_fun (asm_fd_body fd) else [::].

Fixpoint grow (k : nat) (acc : seq funname) : seq funname :=
  if k is k'.+1 then grow k' (undup (acc ++ flatten (map callees acc))) else acc.

(* Functions reachable from [fn] by CALL/JAL, [fn] first. Soundness does
   not need this list to be the exact closure. The checker checks that every
   call target is in it. *)
Definition reach (fn : funname) : seq funname :=
  fn :: [seq g <- grow (size funs) [:: fn] | g != fn].

(* Heights in the call graph, indexed like [R]. A function without calls has
   height 0, and a caller is above its callees. The checker checks that
   height decreases at every call, which rejects recursion. *)
Definition hstep (R : seq funname) (h : seq nat) : seq nat :=
  [seq (if callees f is [::] then 0
        else (foldr maxn 0 [seq nth 0 h (seq.index g R) | g <- callees f]).+1) | f <- R].

Definition heights (R : seq funname) : seq nat := ssrnat.iter (size R) (hstep R) (nseq (size R) 0).

(* ---- Checks on one instruction ------------------------------------------- *)

Section INSTR.

Variables (R : seq funname) (H : seq nat) (fn f : funname) (c : asm_code).

Definition hof (g : funname) : nat := nth 0 H (seq.index g R).

(* A local label followed by an instruction. A jump target stays in the
   body, so never in the tail or at the exit. *)
Definition local_ok (lbl : label) : bool :=
  if find_label lbl c is Ok j then j.+1 < size c else false.

(* Return site of a call at [i], an external LABEL, the first with its name
   in the function, in the label domain. *)
Definition ret_site_ok (i : nat) : bool :=
  if onth c i.+1 is Some ai then
    if asmi_i ai is LABEL ExternalLabel l then
      (if find_label l c is Ok j then j == i.+1 else false) && ((f, l) \in labels)
    else false
  else false.

(* A subroutine's entry label, the first instruction of a function that is
   not an export and has an instruction after it. *)
Definition callee_ok (g : funname) (lbl : label) : bool :=
  if get_fundef funs g is Some gd then
    [&& ~~ asm_fd_export gd, 1 < size (asm_fd_body gd)
      & if find_label lbl (asm_fd_body gd) is Ok j then j == 0 else false]
  else false.

Definition check_instr (i : nat) (ai : asm_i_r) : bool :=
  let next := i.+1 < size c in
  match ai with
  | JMP (g, lbl) => (g == f) && local_ok lbl
  | Jcc lbl _ => next && local_ok lbl
  | JMPI arg => jmpi_ret arg && (f != fn)
  | POPPC => allow_poppc && (f != fn)
  | CALL (g, lbl) | JAL _ (g, lbl) =>
      [&& next, ret_site_ok i, g \in R, g != fn, callee_ok g lbl & hof g < hof f]
  | SysCall _ => false
  | _ =>
      if is_fence_at ai then
        before_fence (take i c) && (next || ((f == fn) && (i.+1 == size c)))
      else next
  end.

End INSTR.

Definition check_body R H fn f (c : asm_code) : bool :=
  all (fun i => if onth c i is Some ai then check_instr R H fn f c i (asmi_i ai) else true)
      (iota 0 (size c)).

Definition check_fun R H fn (f : funname) : bool :=
  if get_fundef funs f is Some fd then
    ((f == fn) || ~~ asm_fd_export fd) && check_body R H fn f (asm_fd_body fd)
  else false.

Definition labels_okb : bool :=
  all (fun fe => all (fun ai => if asmi_i ai is Jcc lbl _ then is_ok (find_label lbl (asm_fd_body fe.2))
                                else true) (asm_fd_body fe.2)) funs.

(* An export's body ends with a fence, and [before_fence] accepts the
   instructions before it. *)
Definition last_fence (c : asm_code) : bool :=
  if onth c (size c).-1 is Some ai then
    is_fence_at (asmi_i ai) && before_fence (take (size c).-1 c)
  else false.

(* ---- Checker ------------------------------------------------------------- *)
Definition check_export (fn : funname) (cap : nat) : bool :=
  let R := reach fn in
  let H := heights R in
  if get_fundef funs fn is Some fd then
    [&& asm_fd_export fd, last_fence (asm_fd_body fd), nth 0 H 0 <= cap,
        all (check_fun R H fn) R, labels_okb & small_dom labels]
  else false.

(* If [check_export] accepts [fn], then [before_fence] accepts the
   instructions before every fence of [fn] and of every function that [fn]
   reaches. *)
Lemma check_export_before_fence fn cap f fd i ai :
  check_export fn cap ->
  f \in reach fn -> get_fundef funs f = Some fd ->
  onth (asm_fd_body fd) i = Some ai -> is_fence_at (asmi_i ai) ->
  before_fence (take i (asm_fd_body fd)).
Proof.
  rewrite /check_export. case: (get_fundef funs fn) => // fd0.
  case/and5P => _ _ _ /allP Hall _ Hf Hfd Hi Hfe.
  have := Hall f Hf. rewrite /check_fun Hfd => /andP [_ /allP Hb].
  have Hs : i < size (asm_fd_body fd).
  { case: ltnP => // Hs. by rewrite onth_default in Hi. }
  have := Hb i. rewrite mem_iota add0n Hs Hi /check_instr => /(_ isT).
  move: Hfe. rewrite /is_fence_at.
  case: (asmi_i ai) => >; rewrite ?andbF //.
  by move=> -> /andP [].
Qed.

End CHECK.
