(* Assembly printer for ARMv8-A (AArch64).

   GNU assembler syntax, with Mach-O relocation operators when the target
   system is macOS (see [pp_ADR]). Each operand is printed as the
   instruction description requests it ([pp_arg]): a general-purpose
   register in its 32-bit W form or its 64-bit X form, by the size it is
   paired with; a shift amount with the name of the shift ([lsl #3]),
   omitted when it is zero. Immediate values are printed as nonnegative
   integers. *)

open Arch_decl
open Utils
open PrintASM
open Asm_utils

(* Architecture imports*)
open Arm_common
open Armv8a_decl
open Armv8a_instr_decl

let arch = armv8a_decl

let imm_pre = "#"

(* We support the following AArch64 memory accesses.
   Offset addressing:
     - A base register and an immediate offset (displacement):
       [<reg>, #<imm>].
     - A base register and a register offset: [<reg>, <reg>].
     - A base register and a scaled register offset:
       [<reg>, <reg>, LSL #<imm>].
*)
let pp_reg_address_aux base disp off scal =
  match (disp, off, scal) with
  | None, None, None ->
      Format.asprintf "[%s]" base
  | Some disp, None, None ->
      Format.asprintf "[%s, %s%s]" base imm_pre disp
  | None, Some off, None ->
      Format.asprintf "[%s, %s]" base off
  | None, Some off, Some scal ->
      Format.asprintf "[%s, %s, lsl %s%s]" base off imm_pre scal
  | _, _, _ ->
      hierror
        ~loc:Lnone
        ~kind:"assembly printing"
        ~internal:true
        "the address computation is too complex: an intermediate variable might be needed"

let pp_imm = pp_imm imm_pre

let pp_register = pp_register arch

(* The 32-bit (W) view of a general-purpose register. *)
let pp_wregister r =
  match pp_register r with
  | "xzr" -> "wzr"
  | "sp" -> "wsp"
  | s -> "w" ^ String.sub s 1 (String.length s - 1)

let pp_reg_address addr =
  let addr = parse_reg_address arch addr in
  pp_reg_address_aux addr.base addr.displacement addr.offset addr.scale

let pp_condt = hash_to_string string_of_condt

(* A SIMD&FP register operand. The width paired with it in the instruction
   description is the element size of its arrangement ([U8] for 16B, [U16]
   for 8H, [U32] for 4S, [U64] for 2D), or [U128] for the Q name of the
   register. *)
let pp_vregister_name = hash_to_string vregister_to_string

let pp_vregister (sz : Wsize.wsize) (r : vregister) =
  let v = pp_vregister_name r in
  let n = String.sub v 1 (String.length v - 1) in
  match sz with
  | Wsize.U8 -> v ^ ".16b"
  | Wsize.U16 -> v ^ ".8h"
  | Wsize.U32 -> v ^ ".4s"
  | Wsize.U64 -> v ^ ".2d"
  | Wsize.U128 -> "q" ^ n
  | Wsize.U256 ->
      hierror ~loc:Lnone ~kind:"assembly printing" ~internal:true
        "no 256-bit view of a SIMD&FP register"

(* A vector element operand [Vn.Ts[index]], for the element size [sz]. *)
let pp_velement (sz : Wsize.wsize) (r : vregister) index =
  let ts =
    match sz with
    | Wsize.U8 -> "b"
    | Wsize.U16 -> "h"
    | Wsize.U32 -> "s"
    | Wsize.U64 -> "d"
    | _ ->
        hierror ~loc:Lnone ~kind:"assembly printing" ~internal:true
          "no vector element of this size"
  in
  Format.asprintf "%s.%s[%s]" (pp_vregister_name r) ts (Z.to_string index)

(* A64 has no conditional execution: a condition is always a proper operand
   (CSEL, CSET, ...), declared last in the argument list, so it is printed
   in place like any other operand. *)
let pp_asm_arg ?(wform = false) ?(vsz = Wsize.U128) (arg : (register, Arch_utils.empty, vregister, rflag, condt) asm_arg) =
  match arg with
  | Condt ct -> pp_condt ct
  | Imm (ws, w) -> pp_imm (Conv.z_unsigned_of_word ws w)
  | Reg r -> if wform then pp_wregister r else pp_register r
  | Regx _ -> .
  | Addr (Areg ra) -> pp_reg_address ra
  | Addr (Arip _) ->
      (* A global is read through its address, see [lower_glob_load]. *)
      hierror
        ~loc:Lnone
        ~kind:"assembly printing"
        ~internal:true
        "memory operand relative to the instruction pointer"
  | ImmRip _ -> assert false (* Only on the ARM M-profile. *)
  | XReg r -> pp_vregister vsz r

(* -------------------------------------------------------------------- *)

(* An operand, as the instruction description requests it. *)
let pp_arg (a : (register, Arch_utils.empty, vregister, rflag, condt) pp_arg) =
  match a with
  | PPa_full (ws, a) -> Some (pp_asm_arg ~wform:(Wsize.size_8_32 ws) ~vsz:ws a)
  | PPa_shift (sk, Imm (ws, n)) ->
      let n = Conv.z_unsigned_of_word ws n in
      if Z.equal n Z.zero then None
      else Some (Format.asprintf "%s %s" sk (pp_imm n))
  | PPa_shift _ -> assert false

(* The operands of an instruction, as its description requests them
   ([pp_arg]). The element operands listed by [velem_operands]
   (armv8a_instr_decl.v) fold a vector register and an immediate index into
   [Vn.Ts[index]]; the index is not printed on its own. *)
let pp_asm_args mn (args : (register, Arch_utils.empty, vregister, rflag, condt) pp_arg list) =
  let elems =
    List.map (fun (r, i) -> (Conv.int_of_nat r, Conv.int_of_nat i)) (velem_operands mn)
  in
  let index i =
    match List.nth_opt args i with
    | Some (PPa_full (_, Imm (ws, w))) -> Conv.z_unsigned_of_word ws w
    | _ ->
        hierror ~loc:Lnone ~kind:"assembly printing" ~internal:true
          "vector element index is not an immediate"
  in
  List.concat
    (List.mapi
       (fun k a ->
         if List.exists (fun (_, i) -> i = k) elems then []
         else
           match List.assoc_opt k elems, a with
           | None, _ -> Option.map_default (fun s -> [ s ]) [] (pp_arg a)
           | Some i, PPa_full (sz, XReg r) -> [ pp_velement sz r (index i) ]
           | Some _, _ ->
               hierror ~loc:Lnone ~kind:"assembly printing" ~internal:true
                 "vector element of a non-vector register")
       args)

let pp_mnemonic op =
  let id = instr_desc Armv8a_decl.armv8a_decl Armv8a_instr_decl.armv8a_op_decl (None, op) in
  let pp = id.id_pp_asm [] in
  String.lowercase_ascii pp.pp_aop_name

(* Split an [ADR] instruction to a global symbol into an [ADRP]/[ADD]
   pair: [ADRP] computes the 4 KiB page of the address and [ADD] adds the
   offset within that page. ELF assemblers write these operands [sym] and
   [:lo12:sym]; Mach-O ones [sym@PAGE] and [sym@PAGEOFF]. *)
let pp_ADR dst p =
  let page, pageoff =
    if is_target_system_macos () then
      let pp_reloc r =
        Format.asprintf "%s@@%s+%a" global_datas_label r Z.pp_print (Conv.z_of_int32 p)
      in
      (pp_reloc "PAGE", pp_reloc "PAGEOFF")
    else
      let addr = pp_rip_address p in
      (addr, ":lo12:" ^ addr)
  in
  [ Instr ("adrp", [ dst; page ]);
    Instr ("add", [ dst; dst; pageoff ]) ]

module Armv8aTarget : AsmTargetBuilder.AsmTarget with
  type reg = Armv8a_decl.register
  and type regx = Arch_utils.empty
  and type xreg = Armv8a_decl.vregister
  and type rflag = Arm_common.rflag
  and type cond = Arm_common.condt
  and type asm_op = armv8a_asm_op
= struct

  type reg = Armv8a_decl.register
  type regx = Arch_utils.empty
  type xreg = Armv8a_decl.vregister
  type rflag = Arm_common.rflag
  type cond = Arm_common.condt
  type asm_op = armv8a_asm_op

  let headers = []

  let text_alignment = []

  let data_segment_header =
    [
      Instr (".p2align", ["5"]);
      Label global_datas_label
    ]

  (* A64 instructions must be 4-byte aligned. *)
  let function_directives = [ Instr (".p2align", ["2"]) ]

  (* With [-dit] or [#[dit]], an export function sets PSTATE.DIT (FEAT_DIT)
     for its body and restores the caller's value. DIT is named by its
     encoding, so no Armv8.4 target is needed, and x16 (IP0) is scratch.
     Arm needs no barrier after the write; Apple asks for a speculation
     barrier, here DSB SY; ISB as for [#init_msf]. *)
  let dit = "s3_3_c4_c2_5"

  let dit_enter =
    [
      Instr ("mrs", [ "x16"; dit ]);
      Instr ("str", [ "x16"; "[sp, #-16]!" ]);
      Instr ("mov", [ "x16"; "#0x1000000" ]);
      Instr ("msr", [ dit; "x16" ]);
      Instr ("dsb", [ "sy" ]);
      Instr ("isb", [])
    ]

  (* This code runs after register clearing, which cleared x16: with
     [-clear-regs], x16 is cleared again once the caller's mode is back. *)
  let dit_leave () =
    [
      Instr ("ldr", [ "x16"; "[sp], #16" ]);
      Instr ("msr", [ dit; "x16" ])
    ]
    @ (if !Glob_options.clear_registers = None then []
       else [ Instr ("mov", [ "x16"; "#0" ]) ])

  (* The return address (X30) is saved on the stack around the body of
     export functions; SP must stay 16-byte aligned. *)
  let function_header (annot : FInfo.f_annot) =
    Instr ("str", [ "x30"; "[sp, #-16]!" ])
    :: (if annot.dit then dit_enter else [])

  let function_tail (annot : FInfo.f_annot) =
    (if annot.dit then dit_leave () else [])
    @ [
      Instr ("ldr", [ "x30"; "[sp], #16" ]);
      Instr ("ret", [])
    ]

  let pp_instr_r fn i =
    match i with
    | ALIGN ->
        (* A64 instructions are fixed-width: code is always 4-byte
           aligned, there is nothing to emit. *)
        []

    | LABEL (_, lbl) ->
        [ Label (string_of_label fn lbl) ]

    | STORELABEL (dst, lbl) ->
        [ Instr ("adr", [ pp_register dst; string_of_label fn lbl ]) ]

    | JMP lbl ->
        [ Instr ("b", [ pp_remote_label lbl ]) ]

    | JMPI arg ->
        begin match arg with
        | Reg R30 -> [ Instr ("ret", []) ]
        | Reg r -> [ Instr ("br", [ pp_register r ]) ]
        | _ ->
            hierror ~loc:Lnone ~kind:"assembly printing"
              "unsupported indirect jump argument"
        end

    | Jcc (lbl, ct) ->
        let iname = Format.asprintf "b.%s" (pp_condt ct) in
        [ Instr (iname, [ string_of_label fn lbl ]) ]

    | JAL (R30, lbl) ->
        [ Instr ("bl", [ pp_call_target lbl ]) ]

    | CALL _
    | JAL _ -> assert false

    | POPPC ->
        [ Instr ("ldr", [ "x30"; "[sp], #16" ]); Instr ("ret", []) ]

    | SysCall op ->
        [ Instr ("bl", [ pp_syscall op ]) ]

    | Declassify_val (lty, a) ->
        declassify_val (fun _lty a -> pp_asm_arg a) lty a

    | Declassify_mem (len, a) ->
        declassify_mem arch len a

    | AsmOp (op, args) ->
        let id = instr_desc Armv8a_decl.armv8a_decl Armv8a_instr_decl.armv8a_op_decl (None, op) in
        let pp = id.id_pp_asm args in
        match op, args with
        | ARMv8A_op (ADR, _), [ dst; Addr (Arip r) ] ->
            pp_ADR (pp_asm_arg dst) r
        | _, _ ->
            let (ARMv8A_op (mn, _)) = op in
            [ Instr (pp_mnemonic op, pp_asm_args mn pp.pp_aop_args) ]

end

module Armv8aBuilder = AsmTargetBuilder.Make(Armv8aTarget)

(* A protect is assembled as [ORR d, a, msf] followed by [CSDB] (see
   [assemble_slh_protect] in armv8a_extra.v). The CSDB keeps every
   instruction after it in program order, other than a branch, from using
   the results of data value or condition flag predictions made for the
   instructions before it. In a run

     ORR d1, a1, b1; CSDB; ORR d2, a2, b2; CSDB; ...; ORR dn, an, bn; CSDB

   the CSDBs other than the last are dropped, provided that no ORR of the
   run reads a register written by an earlier ORR of the run. The only
   instructions moved before a CSDB are then register-to-register ORRs,
   which do not access memory, branch or read a protected value. Every
   later instruction, and so every use of d1 to dn, still comes after the
   last CSDB. A CSDB has no architectural effect, so the printed program
   computes what the assembly program does. The run must be adjacent in the
   assembly code: a label, a call or any other instruction in between ends
   it. *)
let merge_csdb body =
  let is_csdb i =
    match i.asmi_i with
    | AsmOp (ARMv8A_op (CSDB, _), []) -> true
    | _ -> false
  in
  let orr_regs i =
    match i.asmi_i with
    | AsmOp (ARMv8A_op (ORR, { has_shift = None; _ }), [ Reg d; Reg a; Reg b ]) ->
        Some (d, a, b)
    | _ -> None
  in
  (* [written]: the registers written by the ORRs of the current run whose
     CSDB was dropped. *)
  let rec merge written = function
    | o :: c :: rest when is_csdb c && Option.is_some (orr_regs o) ->
        let d, _, _ = Option.get (orr_regs o) in
        let written = d :: written in
        let continues =
          match rest with
          | o' :: c' :: _ when is_csdb c' -> (
              match orr_regs o' with
              | Some (_, a', b') ->
                  not (List.mem a' written || List.mem b' written)
              | None -> false)
          | _ -> false
        in
        if continues then o :: merge written rest
        else o :: c :: merge [] rest
    | i :: rest -> i :: merge [] rest
    | [] -> []
  in
  merge [] body

let merge_csdb_prog prog =
  { prog with
    asm_funcs =
      List.map
        (fun (fn, fd) -> (fn, { fd with asm_fd_body = merge_csdb fd.asm_fd_body }))
        prog.asm_funcs }

let print_prog fmt prog =
  PrintASM.pp_asm fmt (Armv8aBuilder.asm_of_prog (merge_csdb_prog prog))
