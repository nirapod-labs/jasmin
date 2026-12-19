From Paco Require Import paco.

From ITree Require Import
  ITree
  ITreeFacts
  Basics.HeterogeneousRelations
  Interp.Recursion
  Eq.Rutt
  Eq.RuttFacts.

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype ssralg.
From Coq Require Import ZArith.

Require Import
  while
  label
  psem
  one_varmap
  linear
  linear_util
  linear_sem
  linear_facts.
Require Import seq_extra compiler_util relational_logic.
Require stack_zeroization_proof.
Require Export clear_registers.

#[local] Existing Instance withsubword.

Definition set_flags (vm : Vm.t) (fs : seq (var * bool)) : Vm.t :=
  foldl (fun vm fb => vm.[fb.1 <- Vbool fb.2]) vm fs.

Lemma set_flags_eq_ex vm fs : vm =[\ sv_of_list fst fs ] set_flags vm fs.
Proof.
  elim: fs vm => [|[f b] fs ih] vm /=; first by [].
  apply: (eq_exT (vm2 := vm.[f <- Vbool b])); last first.
  + apply: (eq_exI (s2 := sv_of_list fst fs)); last exact: ih.
    by rewrite sv_of_list_cons /=; SvD.fsetdec.
  move=> y hy; rewrite Vm.setP_neq //; apply/eqP => ?; subst y; apply: hy.
  by rewrite sv_of_list_cons /=; SvD.fsetdec.
Qed.

Lemma set_flagsP vm fs :
  uniq (map fst fs) ->
  (forall f b, (f, b) \in fs -> vtype f = abool) ->
  forall f b, (f, b) \in fs -> (set_flags vm fs).[f] = Vbool b.
Proof.
  elim: fs vm => [|[f1 b1] fs ih] vm //= /andP [hf1 huniq] hty f b.
  rewrite in_cons => /orP [/eqP [-> ->] | hin]; last first.
  + by apply: ih => // f' b' h; apply: (hty f' b'); rewrite in_cons h orbT.
  rewrite -(@set_flags_eq_ex _ fs f1); last by move=> /sv_of_listP; apply/negP.
  by rewrite Vm.setP_eq (hty f1 b1) // in_cons eqxx.
Qed.

(* -------------------------------------------------------------------- *)
(* Facts on the analysis of registers that an export may write. *)

Section WRITTEN.

Context
  {asm_op : Type} {asmop : asmOp asm_op}
  {ovmi : one_varmap_info}.

Lemma lcmd_written_cat c1 c2 :
  Sv.Equal (lcmd_written (c1 ++ c2))
    (Sv.union (lcmd_written c1) (lcmd_written c2)).
Proof.
  rewrite /lcmd_written; elim: c1 => [|i c1 ih] /=; first by SvD.fsetdec.
  by move: ih; SvD.fsetdec.
Qed.

Lemma lcmd_callees_cat c1 c2 :
  lcmd_callees (c1 ++ c2) = lcmd_callees c1 ++ lcmd_callees c2.
Proof. by rewrite /lcmd_callees pmap_cat. Qed.

Lemma cr_writtenP unknown lp root x :
  Sv.In x (cr_written unknown lp root) <->
  exists2 f, f \in cr_reach lp root & Sv.In x (cr_fn_written unknown lp root f).
Proof.
  rewrite /cr_written; elim: (cr_reach lp root) => [|f fs ih] /=.
  + split; last by case.
    by move=> h; exfalso; SvD.fsetdec.
  rewrite Sv.union_spec ih; split.
  + case=> [h | [g hg h]].
    * by exists f => //; rewrite mem_head.
    by exists g => //; rewrite in_cons hg orbT.
  case=> g; rewrite in_cons => /orP [/eqP -> | hg] h; first by left.
  by right; exists g.
Qed.

Lemma cr_reach_ext lp1 lp2 root :
  size lp1.(lp_funcs) = size lp2.(lp_funcs) ->
  cr_callees lp1 root =1 cr_callees lp2 root ->
  cr_reach lp1 root = cr_reach lp2 root.
Proof.
  move=> hsz hc; rewrite /cr_reach hsz.
  elim: (size _).+1 [:: root] => [//|n ih] fs /=.
  by rewrite (eq_map hc); case: eqP => // _; apply: ih.
Qed.

Section EXT.

Context (lp1 lp2 : lprog) (root : funname).

Hypothesis hsize : size lp1.(lp_funcs) = size lp2.(lp_funcs).

Hypothesis hinfo : forall f,
  match get_fundef lp1.(lp_funcs) f, get_fundef lp2.(lp_funcs) f with
  | Some fd1, Some fd2 =>
      [/\ lfd_export fd1 = lfd_export fd2
        , lcmd_callees fd1.(lfd_body) = lcmd_callees fd2.(lfd_body)
        & lcmd_written fd1.(lfd_body) = lcmd_written fd2.(lfd_body) ]
  | None, None => True
  | _, _ => False
  end.

Lemma cr_known_ext f : cr_known lp1 root f = cr_known lp2 root f.
Proof using hinfo.
  rewrite /cr_known; move: (hinfo f).
  by case: get_fundef => [fd1|]; case: get_fundef => [fd2|] //= [-> _ _].
Qed.

Lemma cr_callees_ext : cr_callees lp1 root =1 cr_callees lp2 root.
Proof using hinfo.
  move=> f; rewrite /cr_callees cr_known_ext; case: (cr_known lp2 root f) => //.
  move: (hinfo f).
  by case: get_fundef => [fd1|]; case: get_fundef => [fd2|] //= [_ -> _].
Qed.

Lemma cr_written_ext unknown :
  cr_written unknown lp1 root = cr_written unknown lp2 root.
Proof using hsize hinfo.
  rewrite /cr_written (cr_reach_ext hsize cr_callees_ext).
  elim: (cr_reach lp2 root) => //= f fs ->.
  congr Sv.union.
  rewrite /cr_fn_written cr_known_ext; case: (cr_known lp2 root f) => //.
  move: (hinfo f).
  by case: get_fundef => [fd1|]; case: get_fundef => [fd2|] //= [_ _ ->].
Qed.

Context {pd : PointerData}.

Lemma cleared_regs_ext crp lfd1 lfd2 :
  lp1.(lp_rsp) = lp2.(lp_rsp) ->
  lfd1.(lfd_res) = lfd2.(lfd_res) ->
  cleared_regs crp lp1 root lfd1 = cleared_regs crp lp2 root lfd2.
Proof using hsize hinfo.
  move=> hrsp hres.
  by rewrite /cleared_regs /cleared_written_regs /cr_kept hrsp hres cr_written_ext.
Qed.

End EXT.

End WRITTEN.

Section WITH_PARAMS.

Context
  {asm_op syscall_state : Type}
  {ep : EstateParams syscall_state}
  {spp : SemPexprParams}
  {sip : SemInstrParams asm_op syscall_state}
  {ovm_i : one_varmap_info} {vinfo : veneer_info}
  {lbll: label_layout}.

Definition cleared (vm : Vm.t) (x : var) : Prop :=
  exists ws, vtype x = aword ws /\ vm.[x] = @Vword ws 0%R.

(* Specification of the architecture-specific command. From its first
   instruction, it reaches its end and changes only variables in [vars], so
   neither memory nor the syscall state. It clears every register in [xs] and
   sets each flag of [flags] to its value. *)
Definition cr_cmd_spec (xs : seq var) (flags : seq (var * bool)) cmd vars : Prop :=
  forall (lp : lprog) fn lc,
  is_linear_of lp fn (lc ++ cmd) ->
  forall ls,
  lfn ls = fn ->
  lpc ls = size lc ->
  exists vm',
    [/\ lsem_n lp (endpc lp fn) ls (setpc (lset_vm ls vm') (size lc + size cmd))
      , lvm ls =[\ vars ] vm'
      , forall x, x \in xs -> cleared vm' x
      & forall f b, (f, b) \in flags -> vm'.[f] = Vbool b
    ].

Lemma cr_cmd_spec_subset xs ys flags cmd vars :
  {subset xs <= ys} ->
  cr_cmd_spec ys flags cmd vars ->
  cr_cmd_spec xs flags cmd vars.
Proof.
  move=> hsub h lp fn lc hlin ls hfn hpc.
  have [vm' [hsem heq hcl hflags]] := h lp fn lc hlin ls hfn hpc.
  by exists vm'; split => // x /hsub; apply: hcl.
Qed.

Definition is_not_label (i : linstr_r) : bool :=
  if i is Llabel _ _ then false else true.

Record h_clear_registers_params (crp : clear_registers_params) :=
  {
    hcrp_cmd_no_lbl : forall crs xs cmd vars,
      crp.(crp_cmd) crs xs = ok (cmd, vars) ->
      all (fun i => is_not_label (li_i i)) cmd;

    hcrp_cmdP : forall crs xs cmd vars,
      crp.(crp_cmd) crs xs = ok (cmd, vars) ->
      cr_cmd_spec xs crp.(crp_flags) cmd vars;
  }.

Lemma label_in_lcmd_not_label (cmd : lcmd) :
  all (fun i => is_not_label (li_i i)) cmd ->
  label_in_lcmd cmd = [::].
Proof.
  elim: cmd => [|[ii i] cmd ih] //= /andP [hi /ih {}ih].
  by case: i hi.
Qed.

Lemma not_has_label (cmd : lcmd) lbl :
  all (fun i => is_not_label (li_i i)) cmd ->
  ~~ has (is_label lbl) cmd.
Proof.
  elim: cmd => [|[ii i] cmd ih] //= /andP [hi /ih {}ih].
  by case: i hi.
Qed.

(* A common shape for the command: one instruction per register, each
   clearing its register and possibly writing some flags [fl], then a few
   instructions [tl] that set flags and possibly a barrier. *)
Section CMD.

Context (fl : Sv.t) (zero : var -> cexec linstr_r).

Definition cr_zero_spec : Prop :=
  forall x i,
    zero x = ok i ->
    ~ Sv.In x fl /\
    forall lp ls,
    exists2 vm',
      eval_instr lp (MkLI dummy_instr_info i) ls = ok (lnext_pc (lset_vm ls vm'))
      & lvm ls =[\ Sv.add x fl ] vm' /\ cleared vm' x.

Lemma cr_zero_cmdP lp fn xs cs :
  cr_zero_spec ->
  mapM zero xs = ok cs ->
  forall lc lc',
  is_linear_of lp fn (lc ++ map (MkLI dummy_instr_info) cs ++ lc') ->
  forall ls,
  lfn ls = fn ->
  lpc ls = size lc ->
  exists vm',
    [/\ lsem_n lp (endpc lp fn) ls (setpc (lset_vm ls vm') (size lc + size cs))
      , lvm ls =[\ Sv.union (sv_of_list id xs) fl ] vm'
      , forall x, x \in xs -> cleared vm' x
      & forall x, x \in xs -> ~ Sv.In x fl ].
Proof.
  move=> hzero; elim: xs cs => [ | x xs ih] /=.
  + move=> _ [<-] lc lc' _ ls _ hpc; exists (lvm ls); split => //.
    rewrite addn0 -hpc.
    by case: ls {hpc} => *; apply lsem_n_0.
  t_xrbindP=> _ i hi cs' his <- lc lc' hlin ls hfn hpc.
  have [hxfl /(_ lp ls) [vm1 hev [heq1 hx1]]] := hzero x i hi.
  have hlin' :
    is_linear_of lp fn
      ((lc ++ [:: MkLI dummy_instr_info i])
        ++ map (MkLI dummy_instr_info) cs' ++ lc').
  + by rewrite -catA.
  have [|vm2 [hsem2 heq2 hxs2 hfl2]] :=
    ih cs' his _ _ hlin' (lnext_pc (lset_vm ls vm1)) hfn.
  + by rewrite /= hpc size_cat addn1.
  exists vm2; split.
  + apply: (lsem_n_eval_lin (n := 0) hlin hfn) => //.
    * by rewrite addn0.
    * exact: hev.
    by move: hsem2; rewrite /= size_cat /= addn1 addSnnS.
  + apply: (eq_exT (vm2 := vm1)).
    * by apply: eq_exI heq1; rewrite sv_of_list_cons; SvD.fsetdec.
    by apply: eq_exI heq2; rewrite sv_of_list_cons; SvD.fsetdec.
  + move=> y; rewrite in_cons => /orP [/eqP -> | hy]; last exact: hxs2.
    case hxin: (x \in xs); first exact: hxs2.
    have heqx : vm1.[x] = vm2.[x].
    + apply: heq2 => /Sv.union_spec [/sv_of_listP | //].
      by rewrite map_id hxin.
    by move: hx1; rewrite /cleared heqx.
  move=> y; rewrite in_cons => /orP [/eqP -> // | ]; exact: hfl2.
Qed.

Lemma cr_cmd_specI_tl xs ys flags cs tl vars :
  cr_zero_spec ->
  mapM zero xs = ok cs ->
  (forall lp fn lc ls,
     is_linear_of lp fn (lc ++ map (MkLI dummy_instr_info) tl) ->
     lfn ls = fn ->
     lpc ls = size lc ->
     (forall x, x \in xs -> cleared (lvm ls) x) ->
     exists vm',
       [/\ lsem_n lp (endpc lp fn) ls (setpc (lset_vm ls vm') (size lc + size tl))
         , lvm ls =[\ Sv.union (sv_of_list id ys) fl ] vm'
         , forall y, y \in ys -> cleared vm' y
         & forall f b, (f, b) \in flags -> vm'.[f] = Vbool b ]) ->
  Sv.Subset (Sv.union (sv_of_list id (xs ++ ys)) fl) vars ->
  cr_cmd_spec (xs ++ ys) flags (map (MkLI dummy_instr_info) (cs ++ tl)) vars.
Proof.
  move=> hzero his htl hsub lp fn lc.
  rewrite map_cat => hlin ls hfn hpc.
  have [vm1 [hsem1 heq1 hxs1 hfl1]] :=
    cr_zero_cmdP hzero his (lc' := map (MkLI dummy_instr_info) tl) hlin hfn hpc.
  have hlin2 :
    is_linear_of lp fn
      ((lc ++ map (MkLI dummy_instr_info) cs) ++ map (MkLI dummy_instr_info) tl).
  + by rewrite -catA.
  have [|vm2 [hsem2 heq2 hys2 hflags]] :=
    htl lp fn _ (setpc (lset_vm ls vm1) (size lc + size cs)) hlin2 hfn _ hxs1.
  + by rewrite /= size_cat size_map.
  have hxs : Sv.Subset (sv_of_list id xs) (sv_of_list id (xs ++ ys)).
  + by move=> x /sv_of_listP hx; apply/sv_of_listP; rewrite map_cat mem_cat hx.
  have hys : Sv.Subset (sv_of_list id ys) (sv_of_list id (xs ++ ys)).
  + move=> x /sv_of_listP hx; apply/sv_of_listP.
    by rewrite map_cat mem_cat hx orbT.
  exists vm2; split.
  + apply: (lsem_n_trans hsem1).
    by move: hsem2; rewrite /= !size_cat !size_map addnA.
  + apply: (eq_exT (vm2 := vm1)).
    * by apply: eq_exI heq1; SvD.fsetdec.
    by apply: eq_exI heq2; SvD.fsetdec.
  + move=> x; rewrite mem_cat => /orP [hx | hy]; last exact: hys2.
    case hxy: (x \in ys); first exact: hys2.
    rewrite /cleared -(heq2 x); first exact: hxs1.
    move=> /Sv.union_spec [/sv_of_listP | ]; first by rewrite map_id hxy.
    exact: hfl1 x hx.
  exact: hflags.
Qed.

Lemma cr_cmd_specI xs flags cs tl vars :
  cr_zero_spec ->
  mapM zero xs = ok cs ->
  (forall lp fn lc ls,
     is_linear_of lp fn (lc ++ map (MkLI dummy_instr_info) tl) ->
     lfn ls = fn ->
     lpc ls = size lc ->
     (forall x, x \in xs -> cleared (lvm ls) x) ->
     exists vm',
       [/\ lsem_n lp (endpc lp fn) ls (setpc (lset_vm ls vm') (size lc + size tl))
         , lvm ls =[\ fl ] vm'
         & forall f b, (f, b) \in flags -> vm'.[f] = Vbool b ]) ->
  Sv.Subset (Sv.union (sv_of_list id xs) fl) vars ->
  cr_cmd_spec xs flags (map (MkLI dummy_instr_info) (cs ++ tl)) vars.
Proof.
  move=> hzero his htl hsub.
  rewrite -(cats0 xs).
  apply: (cr_cmd_specI_tl hzero his); last by rewrite cats0.
  move=> lp fn lc ls hlin hfn hpc hxs.
  have [vm' [hsem heq hflags]] := htl lp fn lc ls hlin hfn hpc hxs.
  by exists vm'; split => //; apply: eq_exI heq; SvD.fsetdec.
Qed.

End CMD.


Section CLEAR_REGISTERS.

Context
  (crparams : clear_registers_params)
  (hcrparams : h_clear_registers_params crparams)
  (crs_of_fn : funname -> option clear_registers_strategy).

Notation crp_cmd := (crp_cmd crparams).
Notation clear_registers_lfd := (clear_registers_lfd crparams crs_of_fn).
Notation clear_registers_lprog := (clear_registers_lprog crparams crs_of_fn).

Lemma clear_registers_lprog_invariants lp lp' :
  clear_registers_lprog lp = ok lp'
  -> [/\ lp_rip lp = lp_rip lp'
       , lp_rsp lp = lp_rsp lp'
       & lp_globs lp = lp_globs lp'].
Proof.
  rewrite /clear_registers.clear_registers_lprog.
  by t_xrbindP=> lp_funs _ <-.
Qed.

Lemma clear_registers_lprog_get_fundef_aux lp lp' fn :
  clear_registers_lprog lp = ok lp' ->
  if get_fundef lp.(lp_funcs) fn is Some lfd then
    exists2 lfd',
      clear_registers_lfd lp fn lfd = ok lfd' &
      get_fundef lp'.(lp_funcs) fn = Some lfd'
  else get_fundef lp'.(lp_funcs) fn = None.
Proof.
rewrite /clear_registers.clear_registers_lprog.
by t_xrbindP=> lp_funs /(get_map_cfprog_name_gen_aux fn) + <- /=.
Qed.

Lemma clear_registers_lprog_get_fundef lp lp' fn lfd :
  clear_registers_lprog lp = ok lp' ->
  get_fundef lp.(lp_funcs) fn = Some lfd ->
  exists2 lfd',
    clear_registers_lfd lp fn lfd = ok lfd' &
    get_fundef lp'.(lp_funcs) fn = Some lfd'.
Proof. by move=> /(clear_registers_lprog_get_fundef_aux fn) /[swap] ->. Qed.

(* The pass leaves [lfd] unchanged, or appends a command to its body. *)
Lemma clear_registers_lfdE lp fn lfd lfd' :
  clear_registers_lfd lp fn lfd = ok lfd' ->
  lfd' = lfd /\ (crs_of_fn fn = None \/ ~~ lfd_export lfd) \/
  exists crs cmd vars,
    [/\ crs_of_fn fn = Some crs
      , lfd_export lfd
      , crp_cmd crs (cleared_regs crparams lp fn lfd) = ok (cmd, vars)
      , disjoint vars (cr_kept lp.(lp_rsp) lfd)
      , nilp (lcmd_callees cmd)
      , (forall x, x \in crp_regs_if_written crparams ->
           Sv.In x (lcmd_written cmd) -> x \in cleared_regs crparams lp fn lfd)
      & lfd' = map_lfundef (cat^~ cmd) lfd ].
Proof.
  rewrite /clear_registers.clear_registers_lfd.
  case hcrs: crs_of_fn => [crs|]; last by move=> [<-]; left; auto.
  case hexp: lfd_export; last by move=> [<-]; left; auto.
  rewrite /clear_registers_lfd_body.
  t_xrbindP=> -[cmd vars] hcmd.
  t_xrbindP=> hdisj hnil hwr <-.
  right; exists crs, cmd, vars; split => //.
  move=> x hx /Sv_memP hw.
  by move/allP: hwr => /(_ x hx); rewrite hw.
Qed.

Lemma clear_registers_lfd_invariants lp fn lfd lfd' :
  clear_registers_lfd lp fn lfd = ok lfd' ->
  [/\ lfd_info lfd = lfd_info lfd'
    , lfd_align lfd = lfd_align lfd'
    , lfd_tyin lfd = lfd_tyin lfd'
    , lfd_arg lfd = lfd_arg lfd'
    , lfd_tyout lfd = lfd_tyout lfd'
    , lfd_res lfd = lfd_res lfd'
    , lfd_export lfd = lfd_export lfd'
    , lfd_callee_saved lfd = lfd_callee_saved lfd'
    , lfd_stk_max lfd = lfd_stk_max lfd'
    & lfd_frame_size lfd = lfd_frame_size lfd'
    /\ lfd_align_args lfd = lfd_align_args lfd'].
Proof. by move=> /clear_registers_lfdE [[-> _] | [crs [cmd [vars [_ _ _ _ _ _ ->]]]]]. Qed.

Lemma clear_registers_lfd_cat lp fn lfd lfd' :
  clear_registers_lfd lp fn lfd = ok lfd' ->
  exists cmd,
    [/\ label_in_lcmd cmd = [::]
      & lfd' = map_lfundef (cat^~ cmd) lfd ].
Proof using hcrparams.
  move=> /clear_registers_lfdE [[-> _] | [crs [cmd [vars [_ _ hcmd _ _ _ ->]]]]].
  + exists [::]; split => //.
    by case: lfd => > /=; rewrite /map_lfundef /= cats0.
  exists cmd; split => //.
  exact/label_in_lcmd_not_label/(hcrparams.(hcrp_cmd_no_lbl) hcmd).
Qed.

(* The pass adds nothing to the analysis result, except in the command it
   appends to an export, which writes only registers that it clears. So every
   register cleared in the compiled function is one that the pass clears. *)
Lemma cleared_regs_clear_registers lp lp' fn lfd lfd' :
  clear_registers_lprog lp = ok lp' ->
  get_fundef lp.(lp_funcs) fn = Some lfd ->
  get_fundef lp'.(lp_funcs) fn = Some lfd' ->
  {subset cleared_regs crparams lp' fn lfd' <= cleared_regs crparams lp fn lfd}.
Proof.
  move=> hcrlp hlfd hlfd'.
  have [lfd'' hcr] := clear_registers_lprog_get_fundef hcrlp hlfd.
  rewrite hlfd' => -[?]; subst lfd''.
  have [_ hrsp _] := clear_registers_lprog_invariants hcrlp.
  have [_ _ _ _ _ hres _ _ _ _] := clear_registers_lfd_invariants hcr.
  have hkept : cr_kept lp'.(lp_rsp) lfd' = cr_kept lp.(lp_rsp) lfd.
  + by rewrite /cr_kept -hrsp -hres.
  have hget g :
    match get_fundef lp.(lp_funcs) g, get_fundef lp'.(lp_funcs) g return Prop with
    | Some fd, Some fd' => clear_registers_lfd lp g fd = ok fd'
    | None, None => True
    | _, _ => False
    end.
  + have := clear_registers_lprog_get_fundef_aux g hcrlp.
    case: (get_fundef lp.(lp_funcs) g) => [fd [fd' hcrg ->] | ->] //=.
  have hknown g : cr_known lp' fn g = cr_known lp fn g.
  + rewrite /cr_known; move: (hget g).
    case: (get_fundef lp.(lp_funcs) g) => [fd|];
      case: (get_fundef lp'.(lp_funcs) g) => [fd'|] //=.
    by move=> /clear_registers_lfd_invariants [_ _ _ _ _ _ -> _ _ _].
  have hcallees : cr_callees lp' fn =1 cr_callees lp fn.
  + move=> g; rewrite /cr_callees hknown; case: (cr_known lp fn g) => //.
    move: (hget g).
    case: (get_fundef lp.(lp_funcs) g) => [fd|];
      case: (get_fundef lp'.(lp_funcs) g) => [fd'|] //=.
    move=> /clear_registers_lfdE
      [[-> _] // | [crs [cmd [vars [_ _ _ _ /nilP hnil _ ->]]]]] /=.
    by rewrite lcmd_callees_cat hnil cats0.
  have hsize : size lp'.(lp_funcs) = size lp.(lp_funcs).
  + move: hcrlp; rewrite /clear_registers.clear_registers_lprog.
    by t_xrbindP=> funs hfuns <- /=; rewrite (size_mapM hfuns).
  have hreach := cr_reach_ext hsize hcallees.
  move=> x; rewrite {1}/cleared_regs mem_cat => /orP [hs | ].
  + by rewrite /cleared_regs mem_cat -hkept hs.
  rewrite /cleared_written_regs mem_filter.
  move=> /andP [/andP [/Sv_memP hw hnk] hx].
  have /cr_writtenP [g hg hwg] := hw.
  rewrite hreach in hg.
  have [hgx | //] :
    Sv.In x (cr_fn_written (sv_of_list id (crp_regs_if_written crparams)) lp fn g)
    \/ x \in cleared_regs crparams lp fn lfd.
  + move: hwg; rewrite /cr_fn_written hknown.
    case hk: (cr_known lp fn g); last by move=> ?; left.
    move: (hget g) hk; rewrite /cr_known.
    case hgf: (get_fundef lp.(lp_funcs) g) => [fd|];
      case: (get_fundef lp'.(lp_funcs) g) => [fd'|] //= hcrg hk.
    move: hcrg => /clear_registers_lfdE
      [[-> _] | [crs [cmd [vars [_ hexpg _ _ _ hwr ->]]]]] /= hw';
      first by left.
    move: hw' => /(lcmd_written_cat _ _ x) /Sv.union_spec [h | h]; first by left.
    right.
    have /eqP ? : g == fn by move: hk; rewrite hexpg /= orbF.
    subst g; move: hgf; rewrite hlfd => -[?]; subst fd.
    exact: hwr x hx h.
  rewrite /cleared_regs mem_cat; apply/orP; right.
  rewrite /cleared_written_regs mem_filter -hkept hnk hx !andbT.
  by apply/Sv_memP/cr_writtenP; exists g.
Qed.

Lemma find_instrP lp lp' s i :
  clear_registers_lprog lp = ok lp' ->
  find_instr lp s = Some i ->
  find_instr lp' s = Some i.
Proof using hcrparams.
  move=> hcrlp.
  rewrite /find_instr.
  case hlfd: get_fundef => [lfd|//].
  have [lfd' /clear_registers_lfd_cat [cmd [_ ->]] ->] :=
    clear_registers_lprog_get_fundef hcrlp hlfd.
  exact: stack_zeroization_proof.onth_cat_l.
Qed.

Lemma get_label_after_pcP lp lp' s lbl :
  clear_registers_lprog lp = ok lp' ->
  get_label_after_pc lp s = ok lbl ->
  get_label_after_pc lp' s = ok lbl.
Proof using hcrparams.
  move=> hcrlp.
  rewrite /get_label_after_pc.
  case hfind: find_instr => [i|//].
  by rewrite (find_instrP hcrlp hfind).
Qed.

Lemma label_in_lcmdP lp fn lfd lfd' :
  clear_registers_lfd lp fn lfd = ok lfd' ->
  label_in_lcmd lfd'.(lfd_body) = label_in_lcmd lfd.(lfd_body).
Proof using hcrparams.
  move=> /clear_registers_lfd_cat [cmd [hnoext ->]] /=.
  by rewrite label_in_lcmd_cat hnoext cats0.
Qed.

Lemma label_in_lprogP lp lp' :
  clear_registers_lprog lp = ok lp' ->
  label_in_lprog lp' = label_in_lprog lp.
Proof using hcrparams.
  rewrite /clear_registers.clear_registers_lprog /label_in_lprog.
  t_xrbindP=> lp_funcs' hmap <- /=.
  elim: lp.(lp_funcs) lp_funcs' hmap => [|[fn fd] lp_funcs ih] /=.
  + by move=> _ [<-] /=.
  by t_xrbindP=> _ _ fd' /label_in_lcmdP <- <- lp_funcs' /ih <- <- /=.
Qed.

Lemma find_labelP lp fn lfd lfd' lbl pc :
  clear_registers_lfd lp fn lfd = ok lfd' ->
  find_label lbl lfd.(lfd_body) = ok pc ->
  find_label lbl lfd'.(lfd_body) = ok pc.
Proof using hcrparams.
  move=> /clear_registers_lfd_cat [cmd [_ ->]] /=.
  rewrite /find_label -!has_find has_cat find_cat.
  by case: has.
Qed.

Lemma eval_jumpP lp lp' r s1 s2 :
  clear_registers_lprog lp = ok lp' ->
  eval_jump lp r s1 = ok s2 ->
  eval_jump lp' r s1 = ok s2.
Proof using hcrparams.
  move=> hcrlp.
  rewrite /eval_jump.
  case: r => [fn lbl].
  case hlfd: get_fundef => [lfd|] //=.
  have [lfd' hcr ->] /= := clear_registers_lprog_get_fundef hcrlp hlfd.
  by t_xrbindP=> pc /(find_labelP hcr) -> /= ->.
Qed.

Lemma fn_is_exportP lp lp' fn :
  clear_registers_lprog lp = ok lp' ->
  fn_is_export lp' fn = fn_is_export lp fn.
Proof.
  move=> hcrlp; rewrite /fn_is_export.
  case: get_fundef (clear_registers_lprog_get_fundef_aux fn hcrlp) => [lfd|->//].
  by move=> [lfd' /clear_registers_lfd_invariants [_ _ _ _ _ _ -> _ _ _] ->].
Qed.

Lemma eval_instrP lp lp' i s1 s2 :
  clear_registers_lprog lp = ok lp' ->
  eval_instr lp i s1 = ok s2 ->
  eval_instr lp' i s1 = ok s2.
Proof using hcrparams.
  move=> hcrlp.
  rewrite /eval_instr.
  case: i => [ii []] //=.
  + case=> [p|].
    * rewrite (label_in_lprogP hcrlp).
      t_xrbindP=> r nexp lbl /(get_label_after_pcP hcrlp) -> /= w' -> /= vm ->.
      move=> heval.
      rewrite (fn_is_exportP _ hcrlp) nexp.
      exact: eval_jumpP hcrlp heval.
    t_xrbindP=> r nexp w v.
    have [_ <- _] := clear_registers_lprog_invariants hcrlp.
    rewrite (label_in_lprogP hcrlp).
    move=> -> /= -> /= lbl /(get_label_after_pcP hcrlp) -> /= w' -> /= m ->.
    move=> heval.
    rewrite (fn_is_exportP _ hcrlp) nexp.
    exact: eval_jumpP hcrlp heval.
  + t_xrbindP=> w v.
    have [_ <- _] := clear_registers_lprog_invariants hcrlp.
    rewrite (label_in_lprogP hcrlp).
    move=> -> /= -> /= w' -> /= r ->.
    exact: eval_jumpP.
  + by move=> r; apply eval_jumpP.
  + rewrite (label_in_lprogP hcrlp).
    t_xrbindP=> e w v -> /= -> /= r ->.
    exact: eval_jumpP.
  + move=> v lbl. by rewrite (label_in_lprogP hcrlp).
  t_xrbindP=> e lbl b v -> /= -> /=.
  case: b => //.
  case hlfd: get_fundef => [lfd|//] /=.
  have [lfd' hcr ->] /= := clear_registers_lprog_get_fundef hcrlp hlfd.
  by t_xrbindP=> pc /(find_labelP hcr) -> /= ->.
Qed.

Lemma clear_registers_lprog_lsem1 lp lp' s1 s2 :
  clear_registers_lprog lp = ok lp' ->
  step lp s1 = ok s2 ->
  step lp' s1 = ok s2.
Proof using hcrparams.
  move=> hcrlp.
  rewrite /step /find_instr.
  case hlfd: get_fundef => [lfd|//] /=.
  have [lfd' hcr ->] /= := clear_registers_lprog_get_fundef hcrlp hlfd.
  case hpc: oseq.onth => [i|//].
  have [cmd [_ ->]] := clear_registers_lfd_cat hcr.
  rewrite /= (stack_zeroization_proof.onth_cat_l _ hpc).
  by apply eval_instrP.
Qed.

Section ITREE.

Context {E E0: Type -> Type} {wE: with_Error E E0} {rE0 : EventRels E0}.

Section EXPORT.

Context (lp lp' : lprog)
        (pp' : clear_registers_lprog lp = ok lp')
        (fn : funname)
        (lfd : lfundef)
        (cmd : lcmd)
        (hget : get_fundef (lp_funcs lp) fn = Some lfd)
        (hget' : get_fundef (lp_funcs lp') fn = Some (map_lfundef (cat^~ cmd) lfd)).

Let pre s1 s2 :=
  s1 = s2 /\ (lfn s1 = fn -> lpc s1 <= size (lfd_body lfd)).

Let post s1 s2 :=
  s1 = s2 /\ ~endpc lp fn s1.

Lemma iclear_registers_lprog_lsem :
  wkequiv pre (ilsem lp (endpc lp fn)) (ilsem lp' (fun s => endpc lp fn s && endpc lp' fn s)) post.
Proof using hcrparams pp' hget hget'.
  apply wkequiv_iter.
  rewrite /while_body => s _ [<-] hpre.
  case: ifPn => hpc /=; last first.
  + by apply xrutt.xrutt_Ret; constructor; split => //; apply /negP.
  have -> : endpc lp' fn s.
  + move: hpc; rewrite /endpc hget hget' /= size_cat; case: eqP => //.
    move=> h; have := hpre (sym_eq h).
    rewrite leq_eqVlt => /orP [->// | ] hlt _; apply /eqP => heq.
    by have := lt_nm_n (size (lfd_body lfd)) (size cmd); rewrite -heq hlt.
  apply xrutt_facts.xrutt_bind with pre; last first.
  + by move=> s1 s2 hpre'; apply xrutt.xrutt_Ret; constructor.
  apply wkequiv_iresult with (P:= pre); last by split.
  move=> {hpre hpc}s _ s' [<- hpre] hstep; exists s'.
  + by apply: clear_registers_lprog_lsem1 pp' hstep.
  split => // ?; subst fn.
  by apply: stack_zeroization_proof.step_in_bound hstep.
Qed.

End EXPORT.

Definition cr_cleared lp fn lfd (vm : Vm.t) :=
  crs_of_fn fn <> None ->
  lfd_export lfd ->
  (forall x, x \in cleared_regs crparams lp fn lfd -> cleared vm x)
  /\ (forall f b, (f, b) \in crp_flags crparams -> vm.[f] = Vbool b).

Definition cr_post lp fn lfd (s1 s2 s1' s2' : estate) :=
  [/\ escs s1' = escs s2'
    , emem s1' = emem s2'
    , evm s1' =[sv_of_list v_var lfd.(lfd_res)] evm s2'
    & cr_cleared lp fn lfd (evm s2') ].

Lemma iclear_registers_lprogP lp lp' fn lfd :
  clear_registers_lprog lp = ok lp' ->
  get_fundef lp.(lp_funcs) fn = Some lfd ->
  wkequiv_io
    (fun s1 s2 => s1 = s2)
    (ilsem_exportcall lp fn)
    (ilsem_exportcall lp' fn)
    (cr_post lp fn lfd).
Proof using hcrparams.
  move=> hcrlp hlfd s _ <-.
  rewrite /ilsem_exportcall hlfd /=.
  have [lfd' hcr hlfd'] := clear_registers_lprog_get_fundef hcrlp hlfd.
  rewrite hlfd' /= 2!bind_ret_l.
  set s1 := (ls_export_initial (escs s) (emem s) (evm s) fn).
  have hpre1: s1 = s1 /\ (lfn s1 = fn -> lpc s1 <= size (lfd_body lfd)) by split.
  have [[? hnone] | [crs [cmd [vars [hcrs hexport hcmd hdisj _ _ ?]]]]] :=
    clear_registers_lfdE hcr; subst lfd'.
  + (* Nothing appended. *)
    apply xrutt_facts.xrutt_bind with (fun _ _ => lfd_export lfd).
    + by apply xrutt_iresult; t_xrbindP => ->; exists tt.
    move=> _ _ hexport; apply xrutt_facts.xrutt_bind with eq.
    + have h : get_fundef (lp_funcs lp') fn = Some (map_lfundef (cat^~ [::]) lfd).
      + by rewrite hlfd'; case: (lfd) => > /=; rewrite /map_lfundef /= cats0.
      have := iclear_registers_lprog_lsem hcrlp hlfd h hpre1.
      have heq : (fun s0 : lstate => endpc lp fn s0 && endpc lp' fn s0) =1 endpc lp' fn.
      + move=> s2 /=; rewrite /endpc hlfd hlfd'.
        by have /= -> := orKb _ false.
      rewrite (eq_ilsem lp' s1 heq).
      by apply xrutt_facts.xrutt_weaken => // ?? [].
    move=> r _ <-.
    apply xrutt_facts.xrutt_bind with eq.
    + by apply xrutt_iresult => ? ->; eauto.
    move=> _ _ _; apply xrutt.xrutt_Ret; split => //=.
    by move=> hcrs; case: hnone => [// | /negP].
  (* The command is appended. *)
  apply xrutt_facts.xrutt_bind with eq.
  + rewrite (_ : lfd_export (map_lfundef _ lfd) = lfd_export lfd) // hexport.
    by apply xrutt.xrutt_Ret.
  move=> _ _ _; rewrite {2}/ilsem.
  rewrite (split_while (endpc lp fn)).
  rewrite bind_bind.
  apply xrutt_facts.xrutt_bind with (fun s1' s2' => s1' = s2' /\ ~ endpc lp fn s1').
  + have h1 := iclear_registers_lprog_lsem hcrlp hlfd hlfd' hpre1.
    by apply: xrutt_facts.xrutt_weaken h1.
  have hlin : is_linear_of lp' fn (lfd_body lfd ++ cmd).
  + by rewrite /is_linear_of; eauto.
  move=> s2 _ [<-]; rewrite (endpc_untilpc hlfd) (rwP negP) /untilpc negbK.
  move=> /eqP [? hsz]; subst fn.
  case: allP => hall; last first.
  + rewrite /iresult /= bind_throw; apply xrutt.xrutt_CutL => //.
    by rewrite /core_logics.errcutoff /is_error /subevent /resum /fromErr mid12.
  have [vm'' [hsem' heqvm' hzero hflags]] :=
    hcrp_cmdP hcrparams hcmd hlin (ls := s2) erefl (sym_eq hsz).
  have /= := [elaborate lsem_n_ilsem hsem'].
  rewrite /ilsem => ->.
  rewrite unfold_while /endpc /= eqxx hlfd' /= size_cat eqxx /= !bind_ret_l /=.
  move/disjointP: hdisj => hdisj.
  have hres : disjoint vars (sv_of_list v_var lfd.(lfd_res)).
  + apply/disjointP => x hx hxres; apply: (hdisj x hx).
    rewrite /cr_kept; SvD.fsetdec.
  have -> /= : (all (fun x : var => value_eqb (evm s).[x] vm''.[x]) (Sv.elements callee_saved)).
  + apply /allP => x hx.
    have <- : (lvm s2).[x] = vm''.[x]; last by apply hall.
    apply heqvm' => hx'; apply: (hdisj x hx').
    move/Sv_elemsP: hx; rewrite /cr_kept; SvD.fsetdec.
  rewrite bind_ret_l; apply xrutt.xrutt_Ret; split => //=.
  exact: (eq_ex_disjoint_eq_on heqvm' hres).
Qed.

(* At the return of an export compiled with the pass, every register that the
   pass clears holds 0 on its full width and every flag has its fixed value.
   As for the whole compiler, this holds for runs of the compiled program
   whose source run does not fail. *)
Lemma clear_registers_exportcall_cleared lp lp' fn lfd :
  clear_registers_lprog lp = ok lp' ->
  get_fundef lp.(lp_funcs) fn = Some lfd ->
  wkequiv_io
    (fun s1 s2 => s1 = s2)
    (ilsem_exportcall lp fn)
    (ilsem_exportcall lp' fn)
    (fun _ _ _ s2' => cr_cleared lp fn lfd (evm s2')).
Proof using hcrparams.
  move=> hcrlp hlfd s1 s2 heq.
  apply: xrutt_facts.xrutt_weaken (iclear_registers_lprogP hcrlp hlfd heq) => //.
  by move=> ?? [].
Qed.

(* Same fact, as a property of the compiled program alone. It holds for
   every run of the compiled export that returns, whatever the source does. *)

Notation lutt := (core_logics.lutt (fun _ _ => True) (fun _ _ _ => True)).

Lemma lutt_iresult_error {T} (Q : T -> Prop) (e : error) :
  lutt Q (iresult (Error e) : itree E T).
Proof. by rewrite /iresult /Exception.throw /=; apply core_logics.lutt_Vis => // -[]. Qed.

Section UNARY.

Context (lp' : lprog)
        (fn : funname)
        (lfd : lfundef)
        (cmd : lcmd)
        (hget' : get_fundef (lp_funcs lp') fn = Some (map_lfundef (cat^~ cmd) lfd))
        (hnolbl : all (fun i => is_not_label (li_i i)) cmd).

Lemma eval_jump_bound r s s' :
  eval_jump lp' r s = ok s' ->
  lfn s' = fn ->
  lpc s' <= size (lfd_body lfd).
Proof using hget' hnolbl.
  case: r => fn' lbl; rewrite /eval_jump.
  case hg: get_fundef => [fd|//] /=.
  t_xrbindP=> pc + <- /= ?; subst fn'.
  move: hg; rewrite hget' => -[<-] /=.
  rewrite /find_label find_cat size_cat.
  case hb: has.
  + by case: ifP => // _ [<-]; rewrite has_find in hb.
  by rewrite (hasNfind (not_has_label lbl hnolbl)) ltnn.
Qed.

Lemma step_bound s s' :
  step lp' s = ok s' ->
  (lfn s = fn -> lpc s < size (lfd_body lfd)) ->
  lfn s' = fn -> lpc s' <= size (lfd_body lfd).
Proof using hget' hnolbl.
  rewrite /step /find_instr.
  case hget1 : get_fundef => [lfd1 | //].
  case honth: oseq.onth => [i | //].
  rewrite /eval_instr => + hb.
  case: li_i; t_xrbindP.
  + by move=> *; subst s'; apply: hb; assumption.
  + move=> > _ [[??]?] _; t_xrbindP => *; subst s'.
    by apply: hb; assumption.
  + by move=> [x|] r; t_xrbindP => *; apply: eval_jump_bound; eauto.
  + by move=> *; apply: eval_jump_bound; eauto.
  + by move=> *; subst s'; apply: hb; assumption.
  + by move=> *; subst s'; apply: hb; assumption.
  + by move=> *; apply: eval_jump_bound; eauto.
  + by move=> *; apply: eval_jump_bound; eauto.
  + by move=> *; subst s'; apply: hb; assumption.
  move=> ?? [].
  + by move=> *; apply: eval_jump_bound; eauto.
  by move=> > _ _ [?]; subst s'; apply: hb; assumption.
Qed.

End UNARY.

Lemma clear_registers_exportcall_cleared_all lp lp' fn lfd s :
  clear_registers_lprog lp = ok lp' ->
  get_fundef lp.(lp_funcs) fn = Some lfd ->
  lutt (fun s' => cr_cleared lp fn lfd (evm s')) (ilsem_exportcall lp' fn s).
Proof using hcrparams.
  move=> hcrlp hlfd.
  have [lfd' hcr hlfd'] := clear_registers_lprog_get_fundef hcrlp hlfd.
  rewrite /ilsem_exportcall hlfd' /= bind_ret_l.
  have [[? hnone] | [crs [cmd [vars [hcrs hexport hcmd hdisj _ _ ?]]]]] :=
    clear_registers_lfdE hcr; subst lfd'.
  + apply: core_logics.lutt_weaken (core_logics.lutt_true _) => // s' _ hc hex.
    by case: hnone => [// | /negP].
  have hnolbl := hcrparams.(hcrp_cmd_no_lbl) hcmd.
  rewrite (_ : lfd_export (map_lfundef _ lfd) = lfd_export lfd) // hexport /=.
  rewrite bind_ret_l.
  apply: (core_logics.lutt_bind (R := fun s' => cr_cleared lp fn lfd (lvm s'))).
  + rewrite /ilsem (split_while (endpc lp fn)).
    apply: (core_logics.lutt_bind
      (R := fun s1 => lfn s1 = fn /\ lpc s1 = size (lfd_body lfd))).
    + apply: (core_logics.lutt_iter
        (I := fun s1 => lfn s1 = fn -> lpc s1 <= size (lfd_body lfd))) => //.
      move=> s1 hI; rewrite /while_body; case: ifP => hc.
      + rewrite /istep; case hstep: step => [s2|e] /=; last first.
        + apply: (core_logics.lutt_bind (R := fun _ => False)) => //.
          exact: lutt_iresult_error.
        rewrite bind_ret_l; apply core_logics.lutt_Ret => /=.
        apply: (step_bound hlfd' hnolbl hstep) => hfn.
        move/andP: hc => [+ _]; rewrite /endpc hfn eqxx hlfd /=.
        by have := hI hfn; rewrite leq_eqVlt => /orP [/eqP -> | ->]; rewrite ?eqxx.
      apply core_logics.lutt_Ret => /=.
      move: hc; rewrite /endpc hlfd hlfd' /= size_cat.
      case: eqP => // hfn; rewrite -hfn in hI.
      have := hI erefl; rewrite -hfn.
      rewrite leq_eqVlt => /orP [/eqP -> _ | hlt]; first by split.
      by rewrite (ltn_eqF hlt) (ltn_eqF (ltn_addr _ hlt)).
    move=> s1 [hfn hpc].
    have hlin : is_linear_of lp' fn (lfd_body lfd ++ cmd).
    + by rewrite /is_linear_of; eauto.
    have [vm'' [hsem _ hzero hflags]] :=
      hcrp_cmdP hcrparams hcmd hlin hfn hpc.
    have /= := [elaborate lsem_n_ilsem hsem].
    rewrite /ilsem => ->.
    rewrite unfold_while /endpc /= hfn eqxx hlfd' /= size_cat eqxx /=.
    by apply core_logics.lutt_Ret => _ _; split.
  move=> s' hs'; case: allP => _ /=.
  + by rewrite bind_ret_l; apply core_logics.lutt_Ret.
  apply: (core_logics.lutt_bind (R := fun _ => False)) => //.
  exact: lutt_iresult_error.
Qed.

End ITREE.

End CLEAR_REGISTERS.

Lemma h_clear_registers_unsupported :
  h_clear_registers_params clear_registers_unsupported.
Proof. by split. Qed.

End WITH_PARAMS.
