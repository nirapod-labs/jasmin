(* * Return-address integrity of assembly runs *)

(* By [asm_ra_run p isret ep js sg], along the run of [p] from [js] up to
   position [ep], every return reads the word that its matching call wrote.
   A shadow stack [sg] of words records them:
   - CALL and JAL push the word they write, by [return_address_from].
   - POPPC, and JMPI on an argument that [isret] accepts, read a word that
     must be on top of [sg], and pop it.
   Every step succeeds, and the run reaches [ep].

   [asm_ra_path] is a finite stretch of such a run. [asm_ra_path_plain]
   gives one for straight-line code that neither calls nor returns. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq.
Require Import utils oseq word var memory_model low_memory label arch_decl
  arch_sem values.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section RA.

Context {syscall_state : Type} {sc_sem : syscall.syscall_sem syscall_state}
  `{asm_d : asm} {call_conv : calling_convention} {asm_scsem : asm_syscall_sem}
  {vregs : veneer_regs_info} {avs : asm_veneer_sem} {lbll: label_layout}.

Variable p : asm_prog.
Variable isret : asm_arg -> bool.

(* Word read by a return. POPPC pops it, and JMPI reads its argument. *)
Definition asm_ret_word (ai : asm_i_r) (js : asm_state) : option pointer :=
  match ai with
  | POPPC => if eval_POP js is Ok (_, w) then Some w else None
  | JMPI d =>
      if (eval_asm_arg (AK_mem Aligned) (asm_m js) d (lword Uptr) >>= to_pointer) is Ok w
      then Some w else None
  | _ => None
  end.

(* One step of the shadow stack. *)
Definition asm_ra_next (js : asm_state) (sg sg1 : seq pointer) : Prop :=
  match onth (asm_c js) (asm_ip js) with
  | Some ai =>
      match asmi_i ai with
      | CALL _ | JAL _ _ => exists ra, return_address_from p js = Some ra /\ sg1 = ra :: sg
      | POPPC => exists w, asm_ret_word POPPC js = Some w /\ sg = w :: sg1
      | JMPI d =>
          if isret d then exists w, asm_ret_word (JMPI d) js = Some w /\ sg = w :: sg1
          else sg1 = sg
      | _ => sg1 = sg
      end
  | None => sg1 = sg
  end.

Inductive asm_ra_run (ep : funname * nat) : asm_state -> seq pointer -> Prop :=
| ara_end js sg : (asm_f js, asm_ip js) = ep -> asm_ra_run js sg
| ara_step js sg js1 sg1 :
    (asm_f js, asm_ip js) <> ep -> fetch_and_eval p js = ok js1 -> asm_ra_next js sg sg1 ->
    asm_ra_run js1 sg1 -> asm_ra_run js sg.

Inductive asm_ra_path (ep : funname * nat) : asm_state -> seq pointer -> asm_state -> seq pointer -> Prop :=
| arp0 js sg : asm_ra_path js sg js sg
| arpS js sg js1 sg1 js2 sg2 :
    (asm_f js, asm_ip js) <> ep -> fetch_and_eval p js = ok js1 -> asm_ra_next js sg sg1 ->
    asm_ra_path js1 sg1 js2 sg2 -> asm_ra_path js sg js2 sg2.

Lemma asm_ra_run_path ep js sg js' sg' :
  asm_ra_path ep js sg js' sg' -> asm_ra_run ep js' sg' -> asm_ra_run ep js sg.
Proof.
  elim => // j0 g0 j1 g1 j2 g2 hne hs hn _ ih h.
  exact: ara_step hne hs hn (ih h).
Qed.

Lemma asm_ra_path_trans ep js1 sg1 js2 sg2 js3 sg3 :
  asm_ra_path ep js1 sg1 js2 sg2 -> asm_ra_path ep js2 sg2 js3 sg3 ->
  asm_ra_path ep js1 sg1 js3 sg3.
Proof.
  elim => // j0 g0 j1 g1 j2 g2 hne hs hn _ ih h.
  exact: arpS hne hs hn (ih h).
Qed.

(* ---- Straight-line code ---------------------------------------------- *)

Definition asm_plain (ai : asm_i_r) : bool :=
  match ai with
  | AsmOp _ _ | Declassify_val _ _ | Declassify_mem _ _ | ALIGN | LABEL _ _ | STORELABEL _ _
  | SysCall _ => true
  | _ => false
  end.

Lemma asm_plain_step js js1 ai :
  onth (asm_c js) (asm_ip js) = Some ai -> asm_plain (asmi_i ai) ->
  fetch_and_eval p js = ok js1 ->
  [/\ asm_f js1 = asm_f js, asm_c js1 = asm_c js & asm_ip js1 = (asm_ip js).+1].
Proof.
  rewrite /fetch_and_eval => -> + ; rewrite /eval_instr.
  case: (asmi_i ai) => //=.
  + by move=> _ [<-].
  + by move=> k l _ [<-].
  + by move=> d l _; case: encode_label => // w [<-].
  + by move=> o args _; t_xrbindP => m _ <-.
  + by move=> o _; t_xrbindP => m _ <-.
  + by move=> ty a _ [<-].
  by move=> z a _ [<-].
Qed.

Lemma asm_plain_next js sg ai :
  onth (asm_c js) (asm_ip js) = Some ai -> asm_plain (asmi_i ai) -> asm_ra_next js sg sg.
Proof. by rewrite /asm_ra_next => ->; case: (asmi_i ai). Qed.

Lemma asm_ra_path_plain ep n js js' sg :
  asmsem_body_n p ep n js = ok (inl js') ->
  (forall k, k <= n -> exists2 ai, onth (asm_c js) (asm_ip js + k) = Some ai & asm_plain (asmi_i ai)) ->
  asm_ra_path ep js sg js' sg.
Proof.
  elim: n js => [ | n ih] js /=; rewrite /asmsem_body.
  + case: eqP => // hne; case hs: fetch_and_eval => [js1 | ] //= [<-] hk.
    have [ai hai hpl] := hk 0 (leqnn _); rewrite addn0 in hai.
    exact: (arpS (fun h => hne (esym h)) hs (asm_plain_next sg hai hpl) (arp0 _ _ _)).
  case: eqP => // hne; case hs: fetch_and_eval => [js1 | ] //= hn hk.
  have [ai hai hpl] := hk 0 (leq0n _); rewrite addn0 in hai.
  have [hf hc hip] := asm_plain_step hai hpl hs.
  apply: (arpS (fun h => hne (esym h)) hs (asm_plain_next sg hai hpl)).
  apply: (ih js1 hn) => k hk'.
  have [ai' hai' hpl'] := hk k.+1 hk'.
  by exists ai' => //; rewrite hc hip addSnnS.
Qed.

End RA.
