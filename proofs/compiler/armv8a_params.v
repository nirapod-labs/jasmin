(* ARMv8-A (AArch64) architecture parameters for the compiler passes. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype.
From mathcomp Require Import ssralg.
From mathcomp Require Import word_ssrZ.

Require Import
  arch_params
  compiler_util
  constant_prop
  expr
  fexpr
  shift_kind.
Require Import
  clear_registers
  lea
  linearization
  lower_glob_load
  lowering
  stack_alloc_params
  stack_zeroization
  slh_lowering.
Require Import
  arch_decl
  arch_extra
  asm_gen.
Require Import
  armv8a_decl
  armv8a_extra
  armv8a_instr_decl
  armv8a_params_core
  armv8a_lowering
  armv8a_stack_zeroization.

Section Section.
Context {atoI : arch_toIdent}.

(* Wrappers turning [ARMv8AFopn_core] argument triples into [fopn_args]. *)
Definition to_opn '(d, o, e) : fopn_args := (d, Oarmv8a o, e).

Definition ARMv8AFopn_mov x y   := to_opn (ARMv8AFopn_core.mov x y).
Definition ARMv8AFopn_addi x y imm := to_opn (ARMv8AFopn_core.addi x y imm).
Definition ARMv8AFopn_subi x y imm := to_opn (ARMv8AFopn_core.subi x y imm).
Definition ARMv8AFopn_align x y al := to_opn (ARMv8AFopn_core.align x y al).

Definition ARMv8AFopn_smart_addi x y imm :=
  map to_opn (ARMv8AFopn_core.smart_addi x y imm).

Definition ARMv8AFopn_smart_subi x y imm :=
  map to_opn (ARMv8AFopn_core.smart_subi x y imm).

Definition ARMv8AFopn_smart_addi_tmp x tmp imm :=
  map to_opn (ARMv8AFopn_core.smart_addi_tmp x tmp imm).

Definition ARMv8AFopn_smart_subi_tmp x tmp imm :=
  map to_opn (ARMv8AFopn_core.smart_subi_tmp x tmp imm).

(* ------------------------------------------------------------------------ *)
(* Stack alloc parameters. *)

Definition armv8a_mov_ofs
  (x : lval) (tag : assgn_tag) (movk : mov_kind) (y : pexpr) (ofs : pexpr) :
  option instr_r :=
  let mk oa :=
    let: (op, args) := oa in
     Some (Copn [:: x ] tag (Oarmv8a (ARMv8A_op op default_opts)) args) in
  match movk with
  | MK_LEA => mk (ADR, [:: if is_zero Uptr ofs then y else add y ofs ])
  | MK_MOV =>
    match x with
    | Lvar x_ =>
      if is_Pload y then
        if is_zero Uptr ofs then mk (LDR, [:: y ]) else None
      else
        match mk_lea Uptr (add y ofs) with
        | None => None
        | Some lea =>
          match lea.(lea_base), lea.(lea_offset) with
          | None, _ => None (* impossible *)
          | Some base, None =>
            if lea.(lea_disp) == 0%Z then mk (MOV, [:: Plvar base ])
            else
              (* This allows to remove constraint in register allocation *)
              if is_arith_small lea.(lea_disp) then mk (ADD, [:: Plvar base; cast_const lea.(lea_disp) ])
              else
                Some (Copn [:: x ] tag (Oasm (ExtOp Oarmv8a_add_large_imm)) [:: Plvar base; cast_const lea.(lea_disp) ])
          | Some base, Some off =>
            if lea.(lea_disp) == 0%Z then
              let%opt scale := Option.map Z.of_nat (shift_of_scale lea.(lea_scale)) in
              if scale == 0%Z then
                (* we have a special case to avoid a trivial shift of 0 *)
                mk (ADD, [:: Plvar base; Plvar off ])
              else
                let opts := {| has_shift := Some SLSL; opts_size := U64 |} in
                Some (Copn [:: x ] tag (Oarmv8a (ARMv8A_op ADD opts)) [:: Plvar base; Plvar off; eword_of_int U8 scale ])
            else None
          end
        end
    | Lmem _ _ _ _ =>
      if is_zero Uptr ofs then mk (STR, [:: y ]) else None
    | _ => None
    end
  end.

Definition armv8a_immediate (x : var_i) z :=
  Copn [:: Lvar x ] AT_none (Oasm (ExtOp (Oarmv8a_smart_li reg_size))) [:: cast_const z ].

Definition armv8a_swap t (x y z w : var_i) :=
  Copn [:: Lvar x; Lvar y] t (Oasm (ExtOp (Oarmv8a_swap reg_size))) [:: Plvar z; Plvar w].

Definition armv8a_saparams : stack_alloc_params :=
  {|
    sap_mov_ofs := armv8a_mov_ofs;
    sap_immediate := armv8a_immediate;
    sap_swap := armv8a_swap;
  |}.

(* ------------------------------------------------------------------------ *)
(* Linearization parameters. *)

Section LINEARIZATION.

(* X16 and X17 are the AAPCS64 intra-procedure-call scratch registers. *)
Notation vtmpi  := (mk_var_i (to_var R16)).
Notation vtmp2i := (mk_var_i (to_var R17)).

(* --- SP 16-byte alignment invariant --------------------------------------

   On AArch64 the stack pointer must be quadword (16-byte) aligned whenever it
   is used as the base of a memory access. This is an architectural check, not
   merely an ABI convention:

     "When the SP is used as the base address of a calculation, regardless of
      any offset applied by the instruction, if bits [3:0] of the SP are not
      0b0000, there is a misaligned SP." (Arm ARM DDI0487M.a, D1.4.10.2 "SP
      alignment checking", rule RRDMXG, p. D1-7135.)
     "If SP alignment checking is enabled, then the execution of a load or store
      using the SP with a misaligned SP generates a synchronous SP Alignment
      exception on that load or store." (ibid., rule RTFVSM.)

   The check is enabled by SCTLR_ELx.SA / SCTLR_EL1.SA0 (ibid., rule RSTDYJ) and
   is on for EL0 on the platforms we target (e.g. Linux, Apple). See also the
   16-byte stack-alignment requirement of the AAPCS64 (Arm IHI 0055F, "The
   stack", "SP mod 16 = 0" at a public interface), referenced from DDI0487M.a
   B1.2, p. B1-203.

   Jasmin sizes each stack frame to the alignment of the objects it holds
   (sao_align), which for pure 64-bit code would be only 8 bytes, so a raw
   frame size need not be a multiple of 16. The invariant is maintained on
   the oracle side: the stack-alloc oracle raises every function's
   [sao_align] to at least U128 ([sp_min_align] in
   compiler/src/arch_full.ml, applied in varalloc.ml), and frame
   allocations are rounded up to the frame alignment
   ([stack_frame_allocation_size], linearization.v), so every SP
   adjustment is a multiple of 16 and export entry alignment (guaranteed
   16-byte by the platform) is preserved across calls. The operations
   below therefore adjust SP by exactly the size they are given, as the
   [h_linearization_params] specification requires. *)

Definition armv8a_allocate_stack_frame (rspi : var_i) (tmp : option var_i) (sz : Z) :=
  if tmp is Some aux then
    ARMv8AFopn_smart_subi_tmp rspi aux sz
  else
    [:: ARMv8AFopn_subi rspi rspi sz].

Definition armv8a_free_stack_frame (rspi : var_i) (tmp : option var_i) (sz : Z) :=
  if tmp is Some aux then
    ARMv8AFopn_smart_addi_tmp rspi aux sz
  else
    [:: ARMv8AFopn_addi rspi rspi sz].

Definition armv8a_set_up_sp_register
  (rspi : var_i)
  (sf_sz : Z)
  (al : wsize)
  (r : var_i)
  (tmp : var_i) :
  seq fopn_args :=
  (* [al] is the frame's [sao_align], which the oracle guarantees is at
     least U128 (16 bytes); see the SP alignment invariant above. *)
  let load_imm := ARMv8AFopn_smart_subi tmp rspi sf_sz in
  let i0 := ARMv8AFopn_align tmp tmp al in
  let i1 := ARMv8AFopn_mov r rspi in
  let i2 := ARMv8AFopn_mov rspi tmp in
  load_imm ++ [:: i0; i1; i2 ].

Definition armv8a_tmp  : Ident.ident := vname (v_var vtmpi).
Definition armv8a_tmp2 : Ident.ident := vname (v_var vtmp2i).

(* Moves, stores and loads of saved registers: X registers (U64) and, for
   the callee-saved SIMD&FP registers, whole Q registers (U128). The offset
   of a slot is a pointer-sized constant whatever the size of the register. *)
Definition armv8a_lmove (ws : wsize) (xd xs : var_i) :=
  let op := if ws == U128 then ARMv8A_op VMOV (opts_at U8) else ARMv8A_op MOV default_opts in
  ([:: LLvar xd], Oarmv8a op, [:: Rexpr (Fvar xs)]).

Definition armv8a_check_ws ws := (ws == reg_size) || (ws == U128).

(* STRB and STRH store the low byte or halfword of a register, STR on a
   32-bit register its low word (see [store_mn_of_wsize]). A SIMD&FP
   register is stored whole. *)
Definition armv8a_check_store_ws ws := (ws <= U128)%CMP.

Definition armv8a_lstore (ws : wsize) (xd : var_i) (ofs : Z) (xs : var_i) :=
  let mn := if ws == U128 then VSTR else odflt STR (store_mn_of_wsize ws) in
  let opts := {| has_shift := None; opts_size := if (ws <= U16)%CMP then U64 else ws |} in
  ([:: Store Aligned ws (faddv Uptr xd (fconst Uptr ofs))], Oarmv8a (ARMv8A_op mn opts), [:: Rexpr (Fvar xs)]).

Definition armv8a_lload (ws : wsize) (xd : var_i) (xs : var_i) (ofs : Z) :=
  let op := if ws == U128 then ARMv8A_op VLDR (opts_at U128) else ARMv8A_op LDR default_opts in
  ([:: LLvar xd], Oarmv8a op, [:: Load Aligned ws (faddv Uptr xs (fconst Uptr ofs))]).

(* A saved register of size [ws] is stored to or loaded from [SP + ofs]
   directly only when LDR and STR can encode [ofs] for that size, the
   condition checked in assembly generation ([CAmemC_armv8a_ldst] in
   armv8a_decl.v). Otherwise the address of the first slot is computed into
   X17 and the slots are reached from it with small offsets. *)
Definition is_save_slot_offset (ws : wsize) (ofs : Z) : bool := is_ldst_offset ws ofs.

(* Restore saved values from the stack. Unlike ARMv7 (where SP/R13 is an
   ordinary register that LDR can target), an A64 load writes its result through
   the general-purpose (X[]) register accessor, for which register number 31 is
   the zero register ZR, not SP (Arm ARM DDI0487M.a, B1.2, p. B1-206; and the
   LDR encoding takes <Xt>, never <Xt|SP>). The stack-pointer slot therefore
   cannot be reloaded directly: the saved registers are restored first (relative
   to the still-live SP), then the saved stack pointer is loaded into the scratch
   register X17 and copied to SP with a MOV (which reaches SP via the SP[]
   accessor). Large offsets are materialized into X17 as in [lloads_imm_dfl]. *)
Definition armv8a_lloads (rspi : var_i) (to_restore : seq (var * Z)) (spofs : Z) :
    seq fopn_args :=
  let restore_regs :=
    if all (fun '(x, ofs) => is_save_slot_offset (wsize_of_atype (vtype x)) ofs) to_restore then
      map (fun '(x, ofs) =>
             armv8a_lload (wsize_of_atype (vtype x)) (VarI x dummy_var_info) rspi ofs)
          to_restore
    else
      let ofs0 := snd (head (v_var rspi, 0%Z) to_restore) in
      let to_restore := map (fun '(x, ofs) => (x, ofs - ofs0)%Z) to_restore in
      ARMv8AFopn_smart_addi vtmp2i rspi ofs0
        ++ map (fun '(x, ofs) =>
                  armv8a_lload (wsize_of_atype (vtype x)) (VarI x dummy_var_info) vtmp2i ofs)
               to_restore
  in
  let restore_sp :=
    if vtype rspi != aword Uptr then
      (* Not reached: the stack pointer is a pointer-sized register. This
         case only keeps the specification of [lip_lloads] uniform in the
         type of [rspi], which may be any type accepted by
         [armv8a_check_ws]. *)
      [:: armv8a_lload (wsize_of_atype (vtype rspi)) rspi rspi spofs ]
    else if is_save_slot_offset Uptr spofs then
      [:: armv8a_lload Uptr vtmp2i rspi spofs; armv8a_lmove Uptr rspi vtmp2i ]
    else
      ARMv8AFopn_smart_addi vtmp2i rspi spofs
        ++ [:: armv8a_lload Uptr vtmp2i vtmp2i 0; armv8a_lmove Uptr rspi vtmp2i ]
  in
  restore_regs ++ restore_sp.

Definition armv8a_liparams : linearization_params :=
  {|
    lip_tmp  := armv8a_tmp;
    lip_tmp2 := armv8a_tmp2;
    lip_not_saved_stack := [:: armv8a_tmp ];
    lip_allocate_stack_frame := armv8a_allocate_stack_frame;
    lip_free_stack_frame := armv8a_free_stack_frame;
    lip_set_up_sp_register := armv8a_set_up_sp_register;
    lip_lmove := armv8a_lmove;
    lip_check_ws := armv8a_check_ws;
    lip_check_store_ws := armv8a_check_store_ws;
    lip_lstore  := armv8a_lstore;
    lip_lload := armv8a_lload;
    lip_lstores := lstores_imm_dfl armv8a_tmp2 armv8a_lstore ARMv8AFopn_smart_addi is_save_slot_offset;
    lip_lloads  := armv8a_lloads;
  |}.

End LINEARIZATION.


(* ------------------------------------------------------------------------ *)
(* Lowering parameters. *)

#[ local ]
Definition armv8a_fvars_correct
  (fv : fresh_vars)
  {pT : progT}
  (fds : seq fun_decl) :
  bool :=
  fvars_correct (all_fresh_vars fv) (fvars fv) fds.

Definition armv8a_loparams : lowering_params :=
  {|
    lop_lower_i _ := lower_i;
    lop_fvars_correct := armv8a_fvars_correct;
  |}.


(* ------------------------------------------------------------------------ *)
(* Speculative execution operator lowering parameters. *)

(* The expansions of the speculative execution operators (armv8a_extra.v)
   only have register operands. *)
Definition armv8a_sh_lower
  (lvs : seq lval)
  (slho : slh_op)
  (es : seq pexpr) :
  option copn_args :=
  let O x := Oasm (ExtOp x) in
  let%opt _ := oassert (all (fun lv => ~~ is_lval_in_memory lv) lvs) in
  match slho with
  | SLHinit => Some (lvs, O Oarmv8a_SLHinit, es)

  | SLHupdate =>
    let%opt _ := oassert (all is_csel_arg (behead es)) in
    Some (Lnone dummy_var_info ty_msf :: lvs, O Oarmv8a_SLHupdate, es)

  | SLHmove =>
    let%opt _ := oassert (all is_csel_arg es) in
    Some (lvs, O Oarmv8a_SLHmove, es)

  | SLHprotect ws =>
    let%opt _ := oassert ((ws == U32) || (ws == U64)) in
    let%opt _ := oassert (all is_csel_arg es) in
    Some (lvs, O (Oarmv8a_SLHprotect ws), es)

  | SLHprotect_ptr _ _ | SLHprotect_ptr_fail _ _ => None (* Taken into account by stack alloc *)
  end.

Definition armv8a_shparams : sh_params :=
  {|
    shp_lower := armv8a_sh_lower;
  |}.

(* ------------------------------------------------------------------------ *)
(* Assembly generation parameters. *)

Definition condt_of_rflag (r : rflag) : condt :=
  match r with
  | NF => MI_ct
  | ZF => EQ_ct
  | CF => CS_ct
  | VF => VS_ct
  end.

Definition condt_not (c : condt) : condt :=
  match c with
  | EQ_ct => NE_ct
  | NE_ct => EQ_ct
  | CS_ct => CC_ct
  | CC_ct => CS_ct
  | MI_ct => PL_ct
  | PL_ct => MI_ct
  | VS_ct => VC_ct
  | VC_ct => VS_ct
  | HI_ct => LS_ct
  | LS_ct => HI_ct
  | GE_ct => LT_ct
  | LT_ct => GE_ct
  | GT_ct => LE_ct
  | LE_ct => GT_ct
  end.

Definition condt_and (c0 c1 : condt) : option condt :=
  match c0, c1 with
  | CS_ct, NE_ct => Some HI_ct
  | NE_ct, CS_ct => Some HI_ct
  | NE_ct, GE_ct => Some GT_ct
  | GE_ct, NE_ct => Some GT_ct
  | _, _ => None
  end.

Definition condt_or (c0 c1 : condt) : option condt :=
  match c0, c1 with
  | CC_ct, EQ_ct => Some LS_ct
  | EQ_ct, CC_ct => Some LS_ct
  | EQ_ct, LT_ct => Some LE_ct
  | LT_ct, EQ_ct => Some LE_ct
  | _, _ => None
  end.

Definition is_rflags_GE (r0 r1 : rflag) : bool :=
  match r0, r1 with
  | NF, VF => true
  | VF, NF => true
  | _, _ => false
  end.

Fixpoint assemble_cond ii (e : fexpr) : cexec condt :=
  match e with
  | Fvar v =>
      Let r := of_var_e ii v in ok (condt_of_rflag r)

  | Fapp1 Onot e =>
      Let c := assemble_cond ii e in ok (condt_not c)

  | Fapp2 Oand e0 e1 =>
      Let c0 := assemble_cond ii e0 in
      Let c1 := assemble_cond ii e1 in
      if condt_and c0 c1 is Some ct
      then ok ct
      else Error (E.berror ii e "Invalid condition (AND)")

  | Fapp2 Oor e0 e1 =>
      Let c0 := assemble_cond ii e0 in
      Let c1 := assemble_cond ii e1 in
      if condt_or c0 c1 is Some ct
      then ok ct
      else Error (E.berror ii e "Invalid condition (OR)")

  | Fapp2 Obeq (Fvar x0) (Fvar x1) =>
      Let r0 := of_var_e ii x0 in
      Let r1 := of_var_e ii x1 in
      if is_rflags_GE r0 r1
      then ok GE_ct
      else Error (E.berror ii e "Invalid condition (EQ).")

  | _ =>
      Error (E.berror ii e "Can't assemble condition.")
  end.

Definition armv8a_agparams : asm_gen_params :=
  {|
    agp_assemble_cond := assemble_cond;
  |}.

(* ------------------------------------------------------------------------ *)
(* Stack zeroization parameters. *)

Definition armv8a_szparams : stack_zeroization_params :=
  {|
    szp_cmd := stack_zeroization_cmd;
  |}.

(* ------------------------------------------------------------------------ *)
(* Register clearing parameters. *)

(* Caller-saved registers under AAPCS64:
   - general-purpose registers R0-R17. R18 is not in the model, R19-R29 and
     SP are callee-saved, and R30 holds the return address.
   - SIMD&FP registers V0-V7 and V16-V31. V8-V15 are not listed. AAPCS64
     makes their low 64 bits callee-saved, and this model declares them
     callee-saved in full, in [armv8a_call_conv], so an export restores all
     128 bits of each and [iasmsem_exportcall] checks it.
   General-purpose registers come first, so that the first register to clear
   is one of them, as in [armv8a_clear_registers_cmd]. *)
Definition armv8a_clear_regs : seq var :=
  map to_var [:: R0; R1; R2; R3; R4; R5; R6; R7; R8; R9;
                 R10; R11; R12; R13; R14; R15; R16; R17 ]
  ++ map to_var [:: V0; V1; V2; V3; V4; V5; V6; V7;
                    V16; V17; V18; V19; V20; V21; V22; V23;
                    V24; V25; V26; V27; V28; V29; V30; V31 ].

Definition armv8a_clear_flags : seq (var * bool) :=
  [:: (to_var NF, false); (to_var ZF, true); (to_var CF, true);
      (to_var VF, false) ].

(* Both instructions read nothing but an immediate, so they run whatever a
   register holds, even a value that the program never wrote:
   - [MOV x, #0] for a general-purpose register.
   - [MOVI v.2D, #0] for a SIMD&FP register, 0 in both 64-bit elements, so
     in all 128 bits. It is AArch64's zeroing idiom, whereas EOR v, v, v
     would read v. *)
Definition armv8a_clear_reg (x : var) : cexec linstr_r :=
  if vtype x == aword reg_size then
    ok (Lopn [:: LLvar (mk_var_i x) ] (Oarmv8a (ARMv8A_op MOV default_opts))
         [:: Rexpr (fconst reg_size 0) ])
  else if vtype x == aword armv8a_xreg_size then
    ok (Lopn [:: LLvar (mk_var_i x) ] (Oarmv8a (ARMv8A_op VMOVI default_opts))
         [:: Rexpr (fconst U64 0) ])
  else Error (clear_registers.E.error (compiler_util.pp_s "unexpected register type")).

(* Implementation:
     MOV x, #0 for every general-purpose register x to clear
     MOVI v.2D, #0 for every SIMD&FP register v to clear
     CMP r, r where r is the first register to clear, a general-purpose
       register (N=0, Z=1, C=1, V=0)
     DSB SY; ISB (strategy CRSregs_fence) *)
Definition armv8a_clear_registers_cmd
  (crs : clear_registers_strategy) (xs : seq var) : cexec (lcmd * Sv.t) :=
  if xs is r :: _ then
    Let _ :=
      assert (vtype r == aword reg_size)
        (clear_registers.E.error
           (compiler_util.pp_s "the first register to clear is not a general-purpose register"))
    in
    Let cmd := mapM armv8a_clear_reg xs in
    let ri := Rexpr (Fvar (mk_var_i r)) in
    let lflags := [seq LLvar (mk_var_i (to_var f)) | f <- rflags ] in
    let cmp := Lopn lflags (Oarmv8a (ARMv8A_op CMP default_opts)) [:: ri; ri ] in
    let fence :=
      if crs is CRSregs_fence then
        [:: Lopn [::] (Oarmv8a (ARMv8A_op DSB default_opts)) [::]
          ; Lopn [::] (Oarmv8a (ARMv8A_op ISB default_opts)) [::] ]
      else [::]
    in
    let cmd := map (MkLI dummy_instr_info) (cmd ++ cmp :: fence) in
    let vars := sv_of_list fst armv8a_clear_flags in
    ok (cmd, Sv.union (sv_of_list id xs) vars)
  else Error (clear_registers.E.error (compiler_util.pp_s "no register to clear")).

Definition armv8a_crparams : clear_registers_params :=
  {|
    crp_regs := armv8a_clear_regs;
    crp_regs_if_written := [::];
    crp_flags := armv8a_clear_flags;
    crp_cmd := armv8a_clear_registers_cmd;
  |}.

(* ------------------------------------------------------------------------ *)
(* Lowering of the loads from a global. *)

Definition armv8a_is_load (o : asm_op_t) : bool :=
  if o is BaseOp (None, ARMv8A_op mn _) then
    mn \in [:: VLDR; LDR; LDRB; LDRH; LDRSB; LDRSH; LDRSW; LDRW; LDP ]
  else false.

Definition armv8a_laparams : lower_addressing_params :=
  {|
    lap_lower_address :=
      lower_glob_load_prog armv8a_is_load (BaseOp (None, ARMv8A_op ADR default_opts));
  |}.

(* ------------------------------------------------------------------------ *)
(* Shared parameters. *)

Definition armv8a_is_move_op (o : asm_op_t) : bool :=
  match o with
  | BaseOp (None, ARMv8A_op o opts) =>
    if o \in [:: MOV; LDR; STR; STRH; STRB; VMOV; VLDR; VSTR ] then
      ~~ has_shift opts
    else false

  | ExtOp Oarmv8a_SLHmove => true

  | _ =>
      false
  end.

Definition armv8a_params : architecture_params :=
  {|
    ap_sap := armv8a_saparams;
    ap_lip := armv8a_liparams;
    ap_plp := false;
    ap_lop := armv8a_loparams;
    ap_lap := armv8a_laparams;
    ap_agp := armv8a_agparams;
    ap_szp := armv8a_szparams;
    ap_crp := armv8a_crparams;
    ap_shp := armv8a_shparams;
    ap_is_move_op := armv8a_is_move_op;
  |}.

End Section.
