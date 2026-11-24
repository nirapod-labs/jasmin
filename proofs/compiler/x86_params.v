From mathcomp Require Import ssreflect ssrfun ssrbool eqtype.
From mathcomp Require Import word_ssrZ.

Require Import
  arch_params
  compiler_util
  expr
  fexpr.
Require Import
  clear_registers
  linearization
  lowering
  stack_alloc_params
  stack_zeroization
  slh_lowering.
Require Import
  arch_decl
  arch_extra
  asm_gen.
Require Import
  x86_decl
  x86_extra
  x86_instr_decl
  x86_lowering
  x86_stack_zeroization.

Section Section.
Context {atoI : arch_toIdent}.

(* Used to set up stack. *)
Definition x86_op_align (x : var_i) (ws : wsize) (al : wsize) : fopn_args :=
  let f_to_lvar x := LLvar (mk_var_i (to_var x)) in
  let eflags := map f_to_lvar [:: OF; CF; SF; PF; ZF ] in
  let ex := Rexpr (Fvar x) in
  let emask := fconst ws (- wsize_size al) in
  (eflags ++ [:: LLvar x ], Ox86 (AND ws), [:: ex; Rexpr emask ]).

(* ------------------------------------------------------------------------ *)
(* Stack alloc parameters. *)

Definition lea_ptr x y tag ofs : instr_r :=
  Copn [:: x] tag (Ox86 (LEA Uptr)) [:: add y ofs].

Definition x86_mov_ofs x tag movk y ofs :=
  let addr :=
    if movk is MK_LEA
    then
      lea_ptr x y tag ofs
    else
      if is_zero Uptr ofs
      then mov_ws Uptr x y tag
      else lea_ptr x y tag ofs
  in
  Some addr.

Definition x86_immediate x z :=
  mov_ws Uptr (Lvar x) (cast_const z) AT_none.

Definition x86_swap t (x y z w : var_i) :=
  Copn [:: Lvar x; Lvar y] t (Ox86 (XCHG reg_size)) [:: Plvar z; Plvar w].

Definition x86_saparams : stack_alloc_params :=
  {|
    sap_mov_ofs := x86_mov_ofs;
    sap_immediate := x86_immediate;
    sap_swap := x86_swap;
  |}.

(* ------------------------------------------------------------------------ *)
(* Linearization parameters. *)

Section LINEARIZATION.

Notation vtmpi := (mk_var_i (to_var RAX)).
Notation vtmp2i := (mk_var_i (to_var R10)).

Definition x86_allocate_stack_frame (rspi: var_i) (tmp: option var_i) (sz: Z) :=
  let p := Fapp2 (Osub (Op_w Uptr)) (Fvar rspi) (fconst Uptr sz) in
  [:: ([:: LLvar rspi ], Ox86 (LEA Uptr), [:: Rexpr p ])].

Definition x86_free_stack_frame (rspi: var_i) (tmp: option var_i) (sz: Z) :=
  let p := Fapp2 (Oadd (Op_w Uptr)) (Fvar rspi) (fconst Uptr sz) in
  [:: ([:: LLvar rspi ], Ox86 (LEA Uptr), [:: Rexpr p ])].

Definition is_regx_e (e: rexpr) :=
  if e is Rexpr (Fvar x) then is_regx x
  else false.

Definition is_regx_l (x: lexpr) :=
  if x is LLvar x then is_regx x
  else false.

(* TODO: consider using VMOVDQA when the address is known to be aligned *)
Definition x86_lassign (x: lexpr) (ws: wsize) (e: rexpr) :=
  let op := if (ws <= U64)%CMP
            then (if (is_regx_e e || is_regx_l x) && (U32 ≤ ws)%CMP then MOVX else MOV) ws
            else VMOVDQU ws
  in ([:: x ], Ox86 op, [:: e ]).

Definition x86_set_up_sp_register
  (rspi : var_i) (sf_sz : Z) (al : wsize) (r : var_i) (tmp : var_i) : seq fopn_args :=
  let i0 := x86_lassign (LLvar r) Uptr (Rexpr (Fvar rspi)) in
  let i2 := x86_op_align rspi Uptr al in
  i0 :: rcons (if sf_sz != 0%Z then x86_allocate_stack_frame rspi None sf_sz else [::]) i2.

Definition x86_lmove ws (xd xs: var_i) :=
  x86_lassign (LLvar xd) ws (Rexpr (Fvar xs)).

Definition x86_check_ws (_: wsize) := true.
Definition x86_check_store_ws (_: wsize) := true.

Definition x86_lstore (ws: wsize) (xd : var_i) (ofs : Z) (xs :  var_i) :=
  x86_lassign (Store Aligned ws (faddv Uptr xd (fconst Uptr ofs))) ws (Rexpr (Fvar xs)).

Definition x86_lload (ws: wsize) (xd xs: var_i) (ofs : Z) :=
  x86_lassign (LLvar xd) ws (Load Aligned ws (faddv Uptr xs (fconst Uptr ofs))).

Definition x86_tmp := vname (v_var vtmpi).

Definition x86_liparams : linearization_params :=
  {|
    lip_tmp := x86_tmp;
    lip_tmp2 := vname (v_var vtmp2i);
    lip_not_saved_stack := [:: x86_tmp ];
    lip_allocate_stack_frame := x86_allocate_stack_frame;
    lip_free_stack_frame := x86_free_stack_frame;
    lip_set_up_sp_register := x86_set_up_sp_register;
    lip_lmove := x86_lmove;
    lip_check_ws := x86_check_ws;
    lip_check_store_ws := x86_check_store_ws;
    lip_lstore := x86_lstore;
    lip_lload := x86_lload;
    lip_lstores := lstores_dfl x86_lstore;
    lip_lloads := lloads_dfl x86_lload;
  |}.

End LINEARIZATION.

(* ------------------------------------------------------------------------ *)
(* Lowering parameters. *)

Definition x86_loparams : lowering_params :=
  {|
    lop_lower_i := lower_i;
    lop_fvars_correct := fvars_correct;
  |}.


(* ------------------------------------------------------------------------ *)
(* Speculative execution operator lowering parameters. *)

Definition lflags := nseq 5 (Lnone dummy_var_info abool).

Definition is_mmx_protect (ws : wsize) (lvs : seq lval) : bool :=
  match ws, lvs with
  | U64, [:: Lvar y ] => is_regx y
  | _, _ => false
  end.

Definition x86_sh_lower
  (lvs : seq lval)
  (slho : slh_op)
  (es : seq pexpr) :
  option copn_args :=
  let O x := Oasm (ExtOp x) in
  match slho with
  | SLHinit   => Some (lvs, O Ox86SLHinit, es)

  | SLHupdate => Some (Lnone dummy_var_info ty_msf :: lvs, O Ox86SLHupdate, es)

  | SLHmove   => Some (lvs, O (Ox86SLHmove), es)

  | SLHprotect ws =>
    let: (rk, extra) :=
      if (ws <= U64)%CMP
      then if is_mmx_protect ws lvs then (Extra, [::]) else (Normal, lflags)
      else (Normal, [:: Lnone dummy_var_info (aword ws) ])
    in
    Some (extra ++ lvs, O (Ox86SLHprotect rk ws), es)

  | SLHprotect_ptr _ _ | SLHprotect_ptr_fail _ _ => None (* Taken into account by stack alloc *)
  end.

Definition x86_shparams : sh_params :=
  {|
    shp_lower := x86_sh_lower;
  |}.

(* ------------------------------------------------------------------------ *)
(* Assembly generation parameters. *)

Definition not_condt (c : condt) :=
  match c with
  | O_ct => NO_ct
  | NO_ct => O_ct
  | B_ct => NB_ct
  | NB_ct => B_ct
  | E_ct => NE_ct
  | NE_ct => E_ct
  | BE_ct => NBE_ct
  | NBE_ct => BE_ct
  | S_ct => NS_ct
  | NS_ct => S_ct
  | P_ct => NP_ct
  | NP_ct => P_ct
  | L_ct => NL_ct
  | NL_ct => L_ct
  | LE_ct => NLE_ct
  | NLE_ct => LE_ct
  end.

Definition or_condt ii e c1 c2 : cexec condt :=
  match c1, c2 with
  | L_ct, E_ct => ok LE_ct
  | E_ct, L_ct => ok LE_ct
  | B_ct, E_ct => ok BE_ct
  | E_ct, B_ct => ok BE_ct
  | _, _ => Error (E.berror ii e "Invalid condition (OR)")
  end.

Definition and_condt ii e c1 c2 :=
  match c1, c2 with
  | NB_ct, NE_ct => ok NBE_ct
  | NE_ct, NB_ct => ok NBE_ct
  | NE_ct, NL_ct => ok NLE_ct
  | NL_ct, NE_ct => ok NLE_ct
  | _, _ => Error (E.berror ii e "Invalid condition (AND)")
  end.

Definition of_var_e_bool ii (v: var_i) : cexec rflag :=
  match of_var v with
  | Some r => ok r
  | None => Error (asm_gen.E.invalid_flag ii v)
  end.

Fixpoint assemble_cond_r ii (e : fexpr) : cexec condt :=
  match e with
  | Fvar v =>
      Let r := of_var_e_bool ii v in
      match r with
      | OF => ok O_ct
      | CF => ok B_ct
      | ZF => ok E_ct
      | SF => ok S_ct
      | PF => ok P_ct
      end

  | Fapp1 Onot e =>
      Let c := assemble_cond_r ii e in
      ok (not_condt c)

  | Fapp2 Oor e1 e2 =>
      Let c1 := assemble_cond_r ii e1 in
      Let c2 := assemble_cond_r ii e2 in
      or_condt ii e c1 c2

  | Fapp2 Oand e1 e2 =>
      Let c1 := assemble_cond_r ii e1 in
      Let c2 := assemble_cond_r ii e2 in
      and_condt ii e c1 c2

  | Fapp2 Obeq (Fvar x1) (Fvar x2) =>
      Let r1 := of_var_e_bool ii x1 in
      Let r2 := of_var_e_bool ii x2 in
      if ((r1 == SF) && (r2 == OF)) || ((r1 == OF) && (r2 == SF))
      then ok NL_ct
      else Error (E.berror ii e "Invalid condition (NL)")

  | _ => Error (E.berror ii e "don't known how to compile the condition")

  end.

Definition assemble_cond ii (e: fexpr) : cexec condt :=
  assemble_cond_r ii e.

Definition x86_agparams : asm_gen_params :=
  {|
    agp_assemble_cond := assemble_cond;
  |}.

(* ------------------------------------------------------------------------ *)
(* Stack zeroization parameters. *)

Definition x86_szparams : stack_zeroization_params :=
  {|
    szp_cmd := x86_stack_zero_cmd;
  |}.

(* ------------------------------------------------------------------------ *)
(* Register clearing parameters. *)

(* Every general-purpose register except RSP, and every XMM register. All
   are caller-saved under System V. The pass removes results and registers
   that the calling convention marks callee-saved: RBX, RBP, R12-R15 and,
   under Windows, RDI, RSI, XMM6-XMM15. *)
Definition x86_clear_regs : seq var :=
  map to_var [:: RAX; RCX; RDX; RBX; RBP; RSI; RDI;
                 R8; R9; R10; R11; R12; R13; R14; R15 ]
  ++ map to_var xmm_registers.

(* MMX registers are cleared only in exports that may write them. Code can
   put secrets there with #spill_to_mmx. Writing one switches the x87 unit
   to MMX mode, which the System V ABI forbids at the return of a function. *)
Definition x86_clear_regs_if_written : seq var := map to_var regxs.

Definition x86_clear_flags : seq (var * bool) :=
  [:: (to_var OF, false); (to_var CF, false); (to_var SF, false);
      (to_var PF, true); (to_var ZF, true) ].

Definition x86_clear_lflags : seq lexpr :=
  map (fun f => LLvar (mk_var_i (to_var f))) [:: OF; CF; SF; PF; ZF ].

(* [x = #set0()], as [xor r32, r32] or [vpxor ymm, ymm, ymm], reads nothing.
   Its 256-bit form clears the whole YMM register. *)
Definition x86_clear_reg (x : var) : cexec linstr_r :=
  let xi := LLvar (mk_var_i x) in
  if vtype x == aword U64 then
    ok (Lopn (x86_clear_lflags ++ [:: xi ]) (Oasm (ExtOp (Oset0 U64))) [::])
  else if vtype x == aword U256 then
    ok (Lopn [:: xi ] (Oasm (ExtOp (Oset0 U256))) [::])
  else Error (clear_registers.E.error (compiler_util.pp_s "unexpected register type")).

Definition x86_gp_regs (xs : seq var) : seq var := [seq x <- xs | ~~ is_regx x ].
Definition x86_mmx_regs (xs : seq var) : seq var := [seq x <- xs | is_regx x ].

(* [x = #MOVX_64(r)], where [r] holds 0. MOVX is the model's instruction
   that moves a general-purpose register to an MMX register. Its 64-bit form,
   [movq mm, r64], sets the whole MMX register. *)
Definition x86_clear_regx (r x : var) : linstr_r :=
  Lopn [:: LLvar (mk_var_i x) ] (Ox86 (MOVX U64)) [:: Rexpr (Fvar (mk_var_i r)) ].

Definition x86_emms : linstr_r := Lopn [::] (Ox86 EMMS) [::].

Definition x86_clear_cmp (r : var) : linstr_r :=
  let ri := Rexpr (Fvar (mk_var_i r)) in
  Lopn x86_clear_lflags (Ox86 (CMP U64)) [:: ri; ri ].

Definition x86_clear_fence (crs : clear_registers_strategy) : seq linstr_r :=
  if crs is CRSregs_fence then [:: Lopn [::] (Ox86 LFENCE) [::] ] else [::].

(* Implementation:
     x = #set0() for every general-purpose or XMM register x to clear
     x = #MOVX_64(r) for every MMX register x to clear, then EMMS, if there is
       an MMX register to clear. Otherwise nothing, since writing an MMX
       register would itself switch the x87 unit to MMX mode.
     ?{flags} = #CMP(r, r)
     LFENCE (strategy CRSregs_fence)
   where r is the first cleared general-purpose register.
   EMMS comes after the moves. It leaves MMX registers unchanged and only
   marks x87 registers empty, which returns the x87 unit to x87 mode. This
   model has no x87 tag word, so in the proof EMMS has no effect. x87 mode
   at the return lies outside the model.
   The comparison sets OF, CF, SF, PF, ZF and AF, which the model omits, to
   fixed values. After [xor] alone, AF is architecturally undefined. *)
Definition x86_clear_registers_cmd
  (crs : clear_registers_strategy) (xs : seq var) : cexec (lcmd * Sv.t) :=
  if [seq x <- x86_gp_regs xs | vtype x == aword U64 ] is r :: _ then
    Let cmd := mapM x86_clear_reg (x86_gp_regs xs) in
    Let _ :=
      assert (all (fun x => vtype x == aword U64) (x86_mmx_regs xs))
        (clear_registers.E.error (compiler_util.pp_s "unexpected register type"))
    in
    let emms := if x86_mmx_regs xs is [::] then [::] else [:: x86_emms ] in
    let cmd :=
      map (MkLI dummy_instr_info)
        (cmd ++ map (x86_clear_regx r) (x86_mmx_regs xs)
             ++ emms ++ x86_clear_cmp r :: x86_clear_fence crs)
    in
    let vars := sv_of_list fst x86_clear_flags in
    ok (cmd, Sv.union (sv_of_list id xs) vars)
  else Error (clear_registers.E.error (compiler_util.pp_s "no general-purpose register to clear")).

Definition x86_crparams : clear_registers_params :=
  {|
    crp_regs := x86_clear_regs;
    crp_regs_if_written := x86_clear_regs_if_written;
    crp_flags := x86_clear_flags;
    crp_cmd := x86_clear_registers_cmd;
  |}.

(* ------------------------------------------------------------------------ *)
(* Shared parameters. *)

Definition x86_is_move_op (o : asm_op_t) :=
  match o with
  | BaseOp (None, MOV _) => true
  | BaseOp (None, VMOVDQA _) => true
  | BaseOp (None, VMOVDQU _) => true
  | ExtOp Ox86SLHmove => true
  | _ => false
  end.

(* ------------------------------------------------------------------------ *)

Definition x86_params : architecture_params :=
  {|
    ap_sap := x86_saparams;
    ap_lip := x86_liparams;
    ap_plp := false;
    ap_lop := x86_loparams;
    ap_lap := {| lap_lower_address := fun _ p => ok p |};
    ap_agp := x86_agparams;
    ap_szp := x86_szparams;
    ap_crp := x86_crparams;
    ap_shp := x86_shparams;
    ap_is_move_op := x86_is_move_op;
  |}.

End Section.
