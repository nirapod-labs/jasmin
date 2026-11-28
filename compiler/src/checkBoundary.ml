(* -check-boundary <cap> runs the boundary checker on each export of an
   assembly program.

   An export's verdict is the value of the extracted function
   [Boundary_check.check_export] of proofs/compiler/boundary_check.v on this
   architecture's parameters. Its printed depth is the number that
   [check_export] compares with <cap>, its height in its call graph.

   On FAIL, [first_failure] names the first failing check, in the order of
   [check_export]. This explanation is not verified, and verdicts do not
   depend on it. *)

open Arch_decl
open Boundary_check

let nat = Conv.nat_of_int
let int = Conv.int_of_nat

let pp_fn (f : CoreIdent.funname) = f.CoreIdent.fn_name
let pp_label l = "L" ^ Z.to_string (Conv.z_of_pos l)

let pp_arg (ad : _ arch_decl) (a : _ asm_arg) =
  match a with
  | Condt _ -> "<cond>"
  | Imm (ws, w) -> Z.to_string (Conv.z_of_word ws w)
  | ImmRip _ -> "<imm>"
  | Reg r -> ad.toS_r.to_string r
  | Regx r -> ad.toS_rx.to_string r
  | XReg r -> ad.toS_x.to_string r
  | Addr _ -> "<mem>"

let pp_instr (asm_d : _ asm) (i : _ asm_i_r) =
  let ad = asm_d._arch_decl in
  match i with
  | ALIGN -> "ALIGN"
  | LABEL (Label.InternalLabel, l) -> "LABEL internal " ^ pp_label l
  | LABEL (Label.ExternalLabel, l) -> "LABEL external " ^ pp_label l
  | STORELABEL (r, l) ->
      Printf.sprintf "STORELABEL %s, %s" (ad.toS_r.to_string r) (pp_label l)
  | JMP (f, l) -> Printf.sprintf "JMP %s:%s" (pp_fn f) (pp_label l)
  | JMPI a -> "JMPI " ^ pp_arg ad a
  | Jcc (l, _) -> "Jcc " ^ pp_label l
  | JAL (r, (f, l)) ->
      Printf.sprintf "JAL %s, %s:%s" (ad.toS_r.to_string r) (pp_fn f) (pp_label l)
  | CALL (f, l) -> Printf.sprintf "CALL %s:%s" (pp_fn f) (pp_label l)
  | POPPC -> "POPPC"
  | AsmOp (o, args) ->
      let d = asm_d._asm_op_decl.instr_desc_op o in
      let name = (d.id_pp_asm args).pp_aop_name in
      if args = [] then name
      else Printf.sprintf "%s %s" name (String.concat ", " (List.map (pp_arg ad) args))
  | SysCall (Syscall_t.RandomBytes _) -> "SysCall randombytes"
  | Declassify_val _ -> "Declassify_val"
  | Declassify_mem _ -> "Declassify_mem"

(* Describes the part of [check_instr] that fails on instruction [ai], at
   position [i] of code [c] in function [f]. *)
let instr_reason asm_d p bcp r h fn f c i ai =
  let next = i + 1 < List.length c in
  let feq = CoreIdent.F.equal in
  match ai with
  | JMP (g, _) ->
      if not (feq g f) then "jump to another function"
      else "jump target is missing or is the last instruction of the body"
  | Jcc _ ->
      if not next then "conditional jump is the last instruction of the body"
      else "jump target is missing or is the last instruction of the body"
  | JMPI a ->
      if not (bcp.bcp_jmpi_ret a) then "indirect jump that is not a return"
      else "return (JMPI) in the export itself"
  | POPPC ->
      if not bcp.bcp_allow_poppc then "POPPC, which this architecture does not allow"
      else "return (POPPC) in the export itself"
  | CALL (g, lbl) | JAL (_, (g, lbl)) ->
      if not next then "call is the last instruction of the body"
      else if not (ret_site_ok asm_d p f c (nat i)) then
        "the next instruction is not the return label (the first external label with its name, in the label domain)"
      else if not (List.exists (feq g) r) then "callee is not in the list of reached functions"
      else if feq g fn then "call to the export itself"
      else if not (callee_ok asm_d p g lbl) then
        "callee is an export, has fewer than two instructions, or the target is not its entry label"
      else
        Printf.sprintf "callee height %d is not below caller height %d"
          (int (hof r h g)) (int (hof r h f))
  | SysCall _ -> "SysCall (rejected: the printers emit a call to external code)"
  | _ ->
      if is_fence_at asm_d bcp.bcp_is_fence ai then
        if not (bcp.bcp_before_fence (Seq.take (nat i) c)) then
          if i = 0 then "this fence needs instructions before it"
          else
            Printf.sprintf "this fence may not follow %s"
              (pp_instr asm_d (List.nth c (i - 1)).asmi_i)
        else "fence that is the last instruction of a function other than the export"
      else "the body ends with an instruction that falls through"

(* First Jcc of the program whose label is missing. *)
let missing_jcc asm_d p =
  let rec find_fun = function
    | [] -> "a conditional jump has no target label"
    | (f, fd) :: fs ->
        let rec find i = function
          | [] -> find_fun fs
          | ai :: rest ->
              match ai.asmi_i with
              | Jcc (lbl, _) when not (Utils0.is_ok (Arch_sem.find_label asm_d lbl fd.asm_fd_body)) ->
                  Printf.sprintf "%s, instruction %d: %s: target label missing"
                    (pp_fn f) i (pp_instr asm_d ai.asmi_i)
              | _ -> find (i + 1) rest
        in
        find 0 fd.asm_fd_body
  in
  find_fun p.asm_funcs

let first_failure asm_d p bcp fn cap =
  let jr = bcp.bcp_jmpi_ret and isf = bcp.bcp_is_fence and ap = bcp.bcp_allow_poppc in
  let bf = bcp.bcp_before_fence in
  let r = reach asm_d p fn in
  let h = heights asm_d p r in
  match Var0.get_fundef p.asm_funcs fn with
  | None -> "not a function of the program"
  | Some fd ->
    let body = fd.asm_fd_body in
    if not fd.asm_fd_export then "not an export"
    else if not (last_fence asm_d isf bf body) then
      match List.rev body with
      | [] -> "the body is empty"
      | ai :: _ when not (is_fence_at asm_d isf ai.asmi_i) ->
          Printf.sprintf "the last instruction of the body is not a fence: %s"
            (pp_instr asm_d ai.asmi_i)
      | ai :: [] ->
          Printf.sprintf "the final fence %s needs instructions before it"
            (pp_instr asm_d ai.asmi_i)
      | ai :: prev :: _ ->
          Printf.sprintf "the final fence %s may not follow %s"
            (pp_instr asm_d ai.asmi_i) (pp_instr asm_d prev.asmi_i)
    else if not (Ssrnat.leq (Seq.nth Datatypes.O h Datatypes.O) (nat cap)) then
      Printf.sprintf "call depth %d is above the cap %d"
        (int (Seq.nth Datatypes.O h Datatypes.O)) cap
    else
      match List.find_opt (fun g -> not (check_fun asm_d p jr isf bf ap r h (Obj.magic fn) g)) r with
      | Some g ->
          begin match Var0.get_fundef p.asm_funcs g with
          | None -> Printf.sprintf "%s: reached, but not a function of the program" (pp_fn g)
          | Some gd when not (CoreIdent.F.equal g fn) && gd.asm_fd_export ->
              Printf.sprintf "%s: callee is an export" (pp_fn g)
          | Some gd ->
              let c = gd.asm_fd_body in
              let rec find i = function
                | [] -> Printf.sprintf "%s: no failing instruction found" (pp_fn g)
                | ai :: rest ->
                    if check_instr asm_d p jr isf bf ap r h fn g c (nat i) ai.asmi_i
                    then find (i + 1) rest
                    else
                      Printf.sprintf "%s, instruction %d: %s: %s" (pp_fn g) i
                        (pp_instr asm_d ai.asmi_i)
                        (instr_reason asm_d p bcp r h fn g c i ai.asmi_i)
              in
              find 0 c
          end
      | None ->
          if not (labels_okb asm_d p) then missing_jcc asm_d p
          else "the label domain is too large"

let run
    (type reg regx xreg rflag cond asm_op extra_op)
    (module A : Arch_full.Arch
       with type reg = reg
        and type regx = regx
        and type xreg = xreg
        and type rflag = rflag
        and type cond = cond
        and type asm_op = asm_op
        and type extra_op = extra_op)
    (cap : int)
    (p : (reg, regx, xreg, rflag, cond, asm_op) asm_prog) : bool =
  match A.boundary_check_params with
  | None ->
      Utils.hierror ~loc:Utils.Lnone ~kind:"boundary check"
        "-check-boundary is not available for this architecture"
  | Some bcp ->
      let asm_d = A.asm_e.Arch_extra._asm in
      let check ok (fn, fd) =
        if not fd.asm_fd_export then ok
        else begin
          let pass =
            check_export asm_d p bcp.bcp_jmpi_ret bcp.bcp_is_fence
              bcp.bcp_before_fence bcp.bcp_allow_poppc fn (nat cap)
          in
          let depth = int (Seq.nth Datatypes.O (heights asm_d p (reach asm_d p fn)) Datatypes.O) in
          if pass then
            Format.printf "check-boundary: %s PASS (depth %d, cap %d)@." (pp_fn fn) depth cap
          else
            Format.printf "check-boundary: %s FAIL (depth %d, cap %d): %s@." (pp_fn fn) depth cap
              (first_failure asm_d p bcp fn cap);
          ok && pass
        end
      in
      List.fold_left check true p.asm_funcs
