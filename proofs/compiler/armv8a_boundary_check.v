(* ARMv8-A parameters of the boundary checker of boundary_check.v. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq.
Require Import oseq utils var arch_decl boundary_check.
Require Import armv8a_decl armv8a_instr_decl armv8a.

(* DSB SY then ISB form the speculation barrier. Under -clear-regs-fence,
   register clearing ends every export with these two instructions, by
   [armv8a_clear_registers_cmd] in armv8a_params.v. The checker's fence
   is ISB, the second of them, and [armv8a_before_fence] asks for DSB SY
   right before every ISB of a checked function, among them the final ISB
   of an export. *)
Definition armv8a_is_fence
    (ai : @asm_i_r _ _ _ _ _ _ _ armv8a_op_decl) : bool :=
  if ai is AsmOp (ARMv8A_op ISB _) _ then true else false.

(* DSB has no operand in Jasmin and stands for the full system barrier,
   printed DSB SY by [pp_barrier] in armv8a_instr_decl.v. *)
Definition armv8a_is_dsb (ai : @asm_i_r _ _ _ _ _ _ _ armv8a_op_decl) : bool :=
  if ai is AsmOp (ARMv8A_op DSB _) [::] then true else false.

(* The instructions before an ISB end with DSB SY. *)
Definition armv8a_before_fence (c : @asm_code _ _ _ _ _ _ _ armv8a_op_decl) : bool :=
  if onth c (size c).-1 is Some ai then armv8a_is_dsb (asmi_i ai) else false.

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
    bcp_before_fence := armv8a_before_fence;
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

Lemma armv8a_is_dsb_DSB ai :
  armv8a_is_dsb ai -> exists opts, ai = AsmOp (ARMv8A_op DSB opts) [::].
Proof.
  case: ai => // -[] mn opts args; case: mn => //; case: args => // _.
  by exists opts.
Qed.

(* ---- Test on the end of an export's body -------------------------------- *)

Lemma armv8a_last_fence_rcons c ai :
  last_fence (asm_d := armv8a) armv8a_is_fence armv8a_before_fence (rcons c ai) =
  is_fence_at (asm_d := armv8a) armv8a_is_fence (asmi_i ai) && armv8a_before_fence c.
Proof. by rewrite /last_fence size_rcons /= -cats1 onth_cat ltnn subnn take_size_cat. Qed.

Lemma armv8a_before_fence_rcons c ai :
  armv8a_before_fence (rcons c ai) = armv8a_is_dsb (asmi_i ai).
Proof. by rewrite /armv8a_before_fence size_rcons /= -cats1 onth_cat ltnn subnn. Qed.

Lemma armv8a_last_fence_dsb_isb c ii ii' opts opts' :
  last_fence (asm_d := armv8a) armv8a_is_fence armv8a_before_fence
    (c ++ [:: MkAI ii (AsmOp (ARMv8A_op DSB opts) [::]);
              MkAI ii' (AsmOp (ARMv8A_op ISB opts') [::]) ]) = true.
Proof.
  by rewrite -cat1s catA !cats1 armv8a_last_fence_rcons armv8a_before_fence_rcons.
Qed.

Lemma armv8a_last_fence_bare_isb c ii opts :
  (forall c' ii' opts', c <> rcons c' (MkAI ii' (AsmOp (ARMv8A_op DSB opts') [::]))) ->
  last_fence (asm_d := armv8a) armv8a_is_fence armv8a_before_fence
    (rcons c (MkAI ii (AsmOp (ARMv8A_op ISB opts) [::]))) = false.
Proof.
  move=> Hc. rewrite armv8a_last_fence_rcons.
  case/lastP: c Hc => [|c [ii' ai]] Hc; first by [].
  rewrite armv8a_before_fence_rcons /=. case Hd: (armv8a_is_dsb ai); last by [].
  have [opts' Eai] := armv8a_is_dsb_DSB Hd. by case: (Hc c ii' opts'); rewrite Eai.
Qed.

Lemma armv8a_last_fence_inv c :
  last_fence (asm_d := armv8a) armv8a_is_fence armv8a_before_fence c ->
  exists c' ii ii' opts opts',
    c = c' ++ [:: MkAI ii (AsmOp (ARMv8A_op DSB opts) [::]);
                  MkAI ii' (AsmOp (ARMv8A_op ISB opts') [::]) ].
Proof.
  case/lastP: c => [|c [ii' ai']] //. rewrite armv8a_last_fence_rcons => /andP [/= Hf].
  case/lastP: c => [|c [ii ai]] //. rewrite armv8a_before_fence_rcons => /= Hd.
  have [opts' ->] := armv8a_is_fence_at_ISB Hf. have [opts ->] := armv8a_is_dsb_DSB Hd.
  exists c, ii, ii', opts, opts'. by rewrite -cat1s catA !cats1.
Qed.

Corollary armv8a_check_export_dsb_isb p fn fd cap :
  get_fundef (asm_funcs p) fn = Some fd ->
  check_export (asm_d := armv8a) p armv8a_jmpi_ret armv8a_is_fence armv8a_before_fence
    false fn cap ->
  exists c ii ii' opts opts',
    asm_fd_body fd = c ++ [:: MkAI ii (AsmOp (ARMv8A_op DSB opts) [::]);
                              MkAI ii' (AsmOp (ARMv8A_op ISB opts') [::]) ].
Proof.
  rewrite /check_export => -> /and5P [_ H _ _ _]. exact: (armv8a_last_fence_inv H).
Qed.

(* ---- Test on every fence of a checked function --------------------------- *)

(* [armv8a_before_fence] accepts the instructions before position [i] of a
   body only if DSB SY is at position [i - 1]. *)
Lemma armv8a_before_fence_take c i :
  i <= size c -> armv8a_before_fence (take i c) ->
  exists j ii opts,
    i = j.+1 /\ onth c j = Some (MkAI ii (AsmOp (ARMv8A_op DSB opts) [::])).
Proof.
  case: i => [|j] Hs; first by rewrite take0.
  rewrite /armv8a_before_fence size_takel //=.
  have -> : onth (take j.+1 c) j = onth c j by rewrite !onth_nth map_take nth_take.
  case E: (onth c j) => [[ii ai]|] //= Hd. have [opts Eai] := armv8a_is_dsb_DSB Hd.
  exists j, ii, opts. by rewrite E Eai.
Qed.

(* [check_instr] asks for [armv8a_before_fence] at every fence, so
   [check_export] accepts only if every ISB that passes the fence test, in
   the export and in every function that it reaches, comes right after
   DSB SY. An ISB elsewhere than at the end of an export is thus held to
   the same test as the final one. *)
Corollary armv8a_check_export_isb_paired p fn cap f fd i ai :
  check_export (asm_d := armv8a) p armv8a_jmpi_ret armv8a_is_fence armv8a_before_fence
    false fn cap ->
  f \in reach p fn -> get_fundef (asm_funcs p) f = Some fd ->
  onth (asm_fd_body fd) i = Some ai ->
  is_fence_at (asm_d := armv8a) armv8a_is_fence (asmi_i ai) ->
  exists j ii opts,
    i = j.+1 /\
    onth (asm_fd_body fd) j = Some (MkAI ii (AsmOp (ARMv8A_op DSB opts) [::])).
Proof.
  move=> Hck Hf Hfd Hi Hfe. apply: armv8a_before_fence_take.
  - case: leqP => // Hs. by rewrite (onth_default (ltnW Hs)) in Hi.
  - exact: check_export_before_fence Hck Hf Hfd Hi Hfe.
Qed.

Corollary armv8a_check_export_isb_after_dsb p fn cap f fd i ii opts :
  check_export (asm_d := armv8a) p armv8a_jmpi_ret armv8a_is_fence armv8a_before_fence
    false fn cap ->
  f \in reach p fn -> get_fundef (asm_funcs p) f = Some fd ->
  onth (asm_fd_body fd) i = Some (MkAI ii (AsmOp (ARMv8A_op ISB opts) [::])) ->
  exists j ii' opts',
    i = j.+1 /\
    onth (asm_fd_body fd) j = Some (MkAI ii' (AsmOp (ARMv8A_op DSB opts') [::])).
Proof.
  move=> Hck Hf Hfd Hi.
  exact: armv8a_check_export_isb_paired Hck Hf Hfd Hi (armv8a_isb_is_fence_at opts).
Qed.
