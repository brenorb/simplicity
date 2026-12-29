From Coq Require Import ZArith List Lia.
From compcert Require Import Integers AST Ctypes Cop Clight ClightBigstep Memory Maps Errors Events.
Require Import Simplicity.Ty Simplicity.Word Simplicity.Translate Simplicity.BitMachine.
Require Import Simplicity.Util.Option Simplicity.Primitive.Bitcoin.
Require Import C.jet_exec C.jet_application_sep C.jet_frame_copy_layout C.jet_bitmachine_rep.
Require Import C.jet_frame_layout C.jet_write_layout C.jet_output_layout C.jet_spec C.jet_encoding.
Require Import C.jet_wide C.jet_wide_spec C.jet_word_repr C.jet_forWhile_seq.
Require Import C.jets_bitcoin C.jet_bitcoin_linkage C.jet_bitcoin_version_exec.
Require Import C.jet_bitcoin_field_eval C.jet_bitcoin_effects C.jet_bitcoin_wrapper.
Require Import C.jet_bitcoin_hash_getters C.jet_bitcoin_transport C.jet_bitcoin_call C.jet_bitcoin_steps.
Require Import C.jet_bitcoin_totals_spec C.jet_bitcoin_totals_canonical C.jet_bitcoin_totals_local.
Require Import C.jet_bitcoin_fee_spec.
Require Import Simplicity.Alg Simplicity.Util.Monad.Reader.
Require Import C.jet_bitcoin_fee_local C.jet_env_constructible C.jet_frame_constructible_app.
Require Import C.jet_firstFail_spec C.jet_firstFail_list C.jet_bitcoin_count_local.
Require Import C.jet_application_contract C.jet_output_slice C.jet_bitcoin_getter32_exec C.jet_bitcoin_getter32_layout.
Import Values Mem Ctypes ListNotations Clightdefs.
Local Open Scope Z_scope.
Local Opaque bitcoin_ge.
Local Transparent Archi.ptr64.
Set Default Timeout 60.

(** Projection visible to the fee program. Counts must fit the C interface.
    There is no consensus bound on the Word64 entries or the two sums. *)
Record amount_environment := {
  amount_inputs : list int64;
  amount_outputs : list int64;
  amount_index : nat;
  amount_current : (amount_index < List.length amount_inputs)%nat;
  amount_inputs_fit : Z.of_nat (List.length amount_inputs) < wsize 5;
  amount_outputs_fit : Z.of_nat (List.length amount_outputs) < wsize 5
}.

Definition amount_total (xs : list int64) :=
  fold_right Z.add 0 (map Int64.unsigned xs).

Definition amount_op (get : amount_environment -> list int64) :
    CoreSem (ReaderT_CIMonad amount_environment option_CIMonad)
      Word32 (Ty.Sum Ty.Unit Word64) :=
  fun w e => @indexed_list_primitive 5 int64 Word64 (get e)
    (fun x => fw6 (Int64.unsigned x)) w.

Lemma amount_total_value get e :
  Z.of_nat (List.length (get e)) < wsize 5 ->
  total_program (amount_op get) tt e = Some (fw6 (amount_total (get e))).
Proof.
  intro Hlen. rewrite total_program_reader_sem.
  rewrite (@total_run_vals (map Int64.unsigned (get e))).
  - reflexivity.
  - rewrite map_length. exact Hlen.
  - intro w. unfold amount_op, indexed_list_primitive, wz. rewrite nth_error_map.
    destruct (nth_error (get e) (Z.to_nat (@toZ (WordToZ 5) w))); reflexivity.
Qed.

Definition amount_fee :=
  fee_program (total_program (amount_op amount_inputs)) (total_program (amount_op amount_outputs)).

Lemma amount_fee_value e :
  amount_fee tt e = Some (fw6 (amount_total (amount_inputs e) - amount_total (amount_outputs e))).
Proof.
  unfold amount_fee. rewrite <- fee_tail_fromZ.
  exact (@fee_program_reader_sem amount_environment
    (total_program (amount_op amount_inputs)) (total_program (amount_op amount_outputs)) e _ _
    (amount_total_value amount_inputs e (amount_inputs_fit e))
    (amount_total_value amount_outputs e (amount_outputs_fit e))).
Qed.

Lemma amount_sub_mod x y :
  fw6 (x mod Int64.modulus - y mod Int64.modulus) = fw6 (x - y).
Proof.
  unfold fw6. rewrite <- (word_fromZ_mod 6 (x - y)).
  change (2 ^ Z.of_nat (Nat.pow 2 6)) with Int64.modulus.
  rewrite Zminus_mod. symmetry. exact (word_fromZ_mod 6 (x mod Int64.modulus - y mod Int64.modulus)).
Qed.

Definition amount_fee_rep (m : mem) (env : val) (environment : amount_environment)
    (fp : list (block * Z * Z)) : Prop :=
  exists be ebase bt tbase vi vo,
    env = Vptr be (Ptrofs.repr ebase) /\
    0 <= ebase /\ ebase + 56 <= Ptrofs.max_unsigned /\
    0 <= tbase /\ tbase + 488 <= Ptrofs.max_unsigned /\
    Mem.load Mptr m be ebase = Some (Vptr bt (Ptrofs.repr tbase)) /\
    Mem.load Mint64 m bt (tbase + 432) = Some (Vlong vi) /\
    Mem.load Mint64 m bt (tbase + 440) = Some (Vlong vo) /\
    Int64.unsigned vi = amount_total (amount_inputs environment) mod Int64.modulus /\
    Int64.unsigned vo = amount_total (amount_outputs environment) mod Int64.modulus /\
    fp = [(be, ebase, ebase + 8); (bt, tbase + 432, tbase + 448)].

Theorem amount_fee_local_spec :
  application_jet_local_spec_sep f_simplicity_bitcoin_fee bitcoin_ge amount_environment Ty.Unit Word64
    amount_fee_rep
    amount_fee.
Proof.
  intros environment env m bd dbase bs sbase bi bw edge outedge cursor read_cursor [] fp
    (be & ebase & bt & tbase & vi & vo & HEnvVal & He0 & HeM & Ht0 & HtM & HLoad & HVi & HVo &
      HRi & HRo & HFp)
    HSep HB HA [HSedge HSoff] _ _ _ HFrame.
  subst env fp.
  assert (HC : Z.of_nat (bitSize Word64) = 64) by reflexivity.
  rewrite HC in HFrame.
  destruct (frame_loadbytes_at m bs sbase (Vptr bi (Ptrofs.repr edge))
      (Vlong (Int64.repr read_cursor)) HSedge HSoff) as [bytes HBytes].
  set (cells := encode (decode_wide W64 (Int64.zero_ext 64 (Int64.sub vi vo)))).
  assert (HMid : forall ma mc bl,
    Mem.alloc m 0 16 = (ma, bl) -> Mem.storebytes ma bl 0 bytes = Some mc ->
    (forall chunk b ofs v', Mem.load chunk m b ofs = Some v' -> Mem.load chunk mc b ofs = Some v') ->
    (forall b ofs kind p, Mem.perm m b ofs kind p -> Mem.perm mc b ofs kind p) ->
    write_frame_at mc bd dbase bw outedge cursor 64 ->
    exists le1 me,
      Clight2.exec_stmt bitcoin_ge (bitcoin_version_locals bl)
        (bitcoin_wrapper_temps f_simplicity_bitcoin_fee (Vptr be (Ptrofs.repr ebase)) bd dbase bs sbase) mc
        bitcoin_fee_mid E0 le1 me Out_normal /\
      write_effect mc me bd dbase bw outedge cursor 64 cells).
  { intros ma mc bl HAlloc HStore HLP HPP HFrameC.
    destruct (bitcoin_write_wide_step W64 mc bd dbase bw outedge cursor (Int64.sub vi vo) HFrameC)
      as (me & HCall & HEff).
    eexists _, me. split; [|exact HEff].
    eapply exec_bitcoin_fee_mid with (be := be) (ebase := ebase) (bt := bt) (tbase := tbase)
      (vi := vi) (vo := vo).
    - reflexivity.
    - unfold bitcoin_wrapper_temps. apply PTree.gss.
    - unfold bitcoin_wrapper_temps. rewrite PTree.gso by discriminate.
      rewrite PTree.gso by discriminate. apply PTree.gss.
    - lia.
    - lia.
    - lia.
    - lia.
    - exact (HLP _ _ _ _ HLoad).
    - exact (HLP _ _ _ _ HVi).
    - exact (HLP _ _ _ _ HVo).
    - exact HCall. }
  destruct (bitcoin_wrapper_layout_simple f_simplicity_bitcoin_fee
    bitcoin_fee_mid cells (Vptr be (Ptrofs.repr ebase)) m bd dbase bs sbase bw outedge cursor 64 bytes
    bitcoin_fee_getter_body HB HA HBytes ltac:(lia) HFrame
    (fun ma mc bl HAlloc HStore HLP HPP HFrameC =>
      match HMid ma mc bl HAlloc HStore HLP HPP HFrameC with
      | ex_intro _ le1 (ex_intro _ me (conj HEx (conj HC' (conj HP (conj HF (conj HL (conj HPm HV))))))) =>
          ex_intro _ le1 (ex_intro _ me (conj HEx (conj HC' (conj HP (conj HF
            (conj (fun chunk b ofs _ H1 H2 => HL chunk b ofs H1 H2) (conj HPm HV)))))))
      end))
    as (mf & HCall & HCells & HPrefix & HFields & HMem).
  exists mf, (fw6 (amount_total (amount_inputs environment) -
                   amount_total (amount_outputs environment))).
  split; [apply amount_fee_value|]. split; [exact HCall|].
  split; [unfold cells in HCells; rewrite decode_wide64_unsigned, fw6_sub, HRi, HRo, amount_sub_mod in HCells; exact HCells|].
  split; [exact HPrefix|]. split; [exact HFields|]. exact HMem.
Qed.

Lemma amount_fee_constructible e :
  exists m env fp, amount_fee_rep m env e fp /\
    Forall (fun '(b, _, _) => Mem.valid_block m b) fp.
Proof.
  destruct (three_blocks Mem.empty 56 488 0)
    as (m & be & bt & bin & N & _ & _ & Ve & Vt & _ & Pe & Pt & _).
  destruct (built_store_ptr m be 0 bt (Ptrofs.repr 0) 0 8 eq_refl)
    as (m1 & B1 & L1); [intros o Hlen; apply Pe; lia|apply Z.divide_0_r|lia|lia|].
  destruct (built_store_int64 m1 bt 432 (Int64.repr (amount_total (amount_inputs e))) 432 440)
    as (m2 & B2 & L2).
  { eapply built_range_perm; [exact B1|]. intros o Hlen. apply Pt. lia. }
  { exists 54; reflexivity. } { lia. } { lia. }
  destruct (built_store_int64 m2 bt 440 (Int64.repr (amount_total (amount_outputs e))) 440 448)
    as (m3 & B3 & L3).
  { eapply built_range_perm; [exact B2|]. eapply built_range_perm; [exact B1|]. intros o Hlen. apply Pt. lia. }
  { exists 55; reflexivity. } { lia. } { lia. }
  exists m3, (Vptr be (Ptrofs.repr 0)), [(be, 0, 8); (bt, 432, 448)]. split.
  - exists be, 0, bt, 0,
      (Int64.repr (amount_total (amount_inputs e))),
      (Int64.repr (amount_total (amount_outputs e))).
    repeat split; try reflexivity; try (change (0 <= 0); lia);
      try (change (56 <= 18446744073709551615); lia);
      try (change (488 <= 18446744073709551615); lia).
    + rewrite (proj1 B3), (proj1 B2); try (left; exact N). exact L1.
    + rewrite (proj1 B3); [exact L2|right; left; cbn; lia].
    + exact L3.
    + apply Int64.unsigned_repr_eq.
    + apply Int64.unsigned_repr_eq.
  - constructor; [exact (proj1 (proj2 (proj2 B3)) _ (proj1 (proj2 (proj2 B2)) _ (proj1 (proj2 (proj2 B1)) _ Ve)))|].
    constructor; [exact (proj1 (proj2 (proj2 B3)) _ (proj1 (proj2 (proj2 B2)) _ (proj1 (proj2 (proj2 B1)) _ Vt)))|constructor].
Qed.

Definition amount_count (get : amount_environment -> list int64) :=
  first_fail_program 5 (amount_op get :
    AssertionSem (ReaderT_CIMonadZero amount_environment option_Monad_Zero)
      Word32 (Ty.Sum Ty.Unit Word64)).

Lemma amount_count_length (get : amount_environment -> list int64) e :
  Z.of_nat (List.length (get e)) < wsize 5 ->
  amount_count get tt e = Some (@fromZ (WordToZ 5) (Z.of_nat (List.length (get e)))).
Proof.
  intro Hbound. unfold amount_count. rewrite first_fail_program_reader_sem.
  apply first_fail_list_count. exact Hbound.
Qed.

Definition amount_count_rep delta (count : amount_environment -> Z)
    (m : mem) (env : val) (environment : amount_environment) : Prop :=
  exists be ebase bt txbase value,
    env = Vptr be (Ptrofs.repr ebase) /\
    0 <= ebase <= Ptrofs.max_unsigned /\ 0 <= txbase /\ txbase + 488 <= Ptrofs.max_unsigned /\
    Mem.load Mptr m be ebase = Some (Vptr bt (Ptrofs.repr txbase)) /\
    Mem.load Mint64 m bt (txbase + delta) = Some (Vlong value) /\
    Int64.unsigned value = count environment.

Lemma amount_count_local_spec f field delta count
    (spec : tySem Ty.Unit -> amount_environment -> option (tySem Word32)) :
  0 <= delta <= 488 ->
  f.(fn_vars) = f_simplicity_bitcoin_version.(fn_vars) ->
  f.(fn_params) = f_simplicity_bitcoin_version.(fn_params) ->
  f.(fn_temps) = f_simplicity_bitcoin_version.(fn_temps) ->
  f.(fn_return) = tbool -> f.(fn_body) = bitcoin_getter32_body field ->
  (match (Clight.genv_cenv bitcoin_ge)!_bitcoinTransaction with
   | Some co => field_offset (Clight.genv_cenv bitcoin_ge) field (co_members co) = OK (delta, Full)
   | None => False end) ->
  (forall environment, spec tt environment = Some (@fromZ (WordToZ 5) (count environment))) ->
  application_jet_local_spec f bitcoin_ge amount_environment Ty.Unit Word32
    (amount_count_rep delta count) spec.
Proof.
  intros HD HVars HParams HTemps HRet HBody HField HSpec
    environment env m bd dbase bs sbase bi bw edge outedge cursor read_cursor []
    (be & ebase & bt & txbase & value & HEnvVal & HE & HT & HM & HEnv & HValue & HR)
    HB HA [HSedge HSoff] _ _ _ HFrame.
  subst env.
  destruct (frame_loadbytes_at m bs sbase (Vptr bi (Ptrofs.repr edge))
      (Vlong (Int64.repr read_cursor)) HSedge HSoff) as [bytes HBytes].
  change (write_frame_at m bd dbase bw outedge cursor 32) in HFrame.
  destruct (eval_bitcoin_getter32_layout f field delta
      m bd dbase bs sbase bw outedge cursor be ebase bt txbase value bytes
      HVars HParams HTemps HRet HBody HField HB HA HBytes HE HT ltac:(lia) ltac:(lia)
      HEnv HValue HFrame)
    as (mf & HCall & HOutput & HPrefix & HFields & HMemory).
  exists mf, (decode_wide W32 (Int64.zero_ext 32 value)). split.
  - rewrite HSpec, (bitcoin_count_carrier_encoding value (count environment) HR). reflexivity.
  - split; [exact HCall | ]. split.
    + apply (wide_output_at_encode W32); [ | exact HOutput].
      destruct HFrame as (_ & _ & _ & HC & _). change (32 <= cursor); lia.
    + split; [exact HPrefix | ]. split; [exact HFields | ].
      intros chunk b ofs HV Hd Hw. apply HMemory; [exact HV | exact Hd | ].
      destruct Hw as [Hw | [Hw | Hw]]; [left; exact Hw | right; left | right; right; exact Hw].
      assert (HC : 32 <= cursor) by (destruct HFrame as (_ & _ & _ & HC & _); lia).
      pose proof (slice_write_low_bound 32 outedge cursor ltac:(lia) HC) as HBound.
      change (ofs + size_chunk chunk <= outedge + 8 * ((cursor - 32) / 64)) in Hw. lia.
Qed.

Definition amount_inputs_rep := amount_count_rep 448
  (fun environment => Z.of_nat (length (amount_inputs environment))).
Definition amount_outputs_rep := amount_count_rep 456
  (fun environment => Z.of_nat (length (amount_outputs environment))).

Theorem amount_inputs_local_spec :
  application_jet_local_spec f_simplicity_bitcoin_num_inputs bitcoin_ge amount_environment Ty.Unit Word32
    amount_inputs_rep
    (amount_count amount_inputs).
Proof.
  eapply amount_count_local_spec;
    [lia | reflexivity | reflexivity | reflexivity | reflexivity |
     exact bitcoin_num_inputs_getter32_body | exact bitcoin_tx_num_inputs_field | ].
  intro e. apply amount_count_length. apply amount_inputs_fit.
Qed.

Theorem amount_outputs_local_spec :
  application_jet_local_spec f_simplicity_bitcoin_num_outputs bitcoin_ge amount_environment Ty.Unit Word32
    amount_outputs_rep
    (amount_count amount_outputs).
Proof.
  eapply amount_count_local_spec;
    [lia | reflexivity | reflexivity | reflexivity | reflexivity |
     exact bitcoin_num_outputs_getter32_body | exact bitcoin_tx_num_outputs_field | ].
  intro e. apply amount_count_length. apply amount_outputs_fit.
Qed.

(** Closed examples exercise both directions of subtraction and wraparound. *)
Definition single_input (x : Z) (y : option Z) : amount_environment.
Proof.
  refine {| amount_inputs := [Int64.repr x];
            amount_outputs := match y with None => [] | Some z => [Int64.repr z] end;
            amount_index := 0%nat |}.
  - constructor.
  - change (1 < 4294967296). lia.
  - destruct y; [change (1 < 4294967296)|change (0 < 4294967296)]; lia.
Defined.

Example positive_fee : amount_fee tt (single_input 100 (Some 90)) = Some (fw6 10).
Proof. rewrite amount_fee_value. reflexivity. Qed.

Example empty_outputs :
  amount_fee tt (single_input 100 None) = Some (fw6 100) /\
  amount_count amount_outputs tt (single_input 100 None) = Some (@fromZ (WordToZ 5) 0).
Proof.
  split. rewrite amount_fee_value. reflexivity.
  rewrite amount_count_length by apply amount_outputs_fit. reflexivity.
Qed.

Example negative_fee : amount_fee tt (single_input 1 (Some 2)) = Some (fw6 (-1)).
Proof. rewrite amount_fee_value. reflexivity. Qed.

Example high_bit : amount_fee tt (single_input 9223372036854775808 None) =
  Some (fw6 9223372036854775808).
Proof. rewrite amount_fee_value. reflexivity. Qed.

Definition overflowing_inputs : amount_environment.
Proof.
  refine {| amount_inputs := [Int64.repr 18446744073709551615; Int64.one];
            amount_outputs := []; amount_index := 1%nat |}.
  - constructor.
  - change (2 < 4294967296). lia.
  - change (0 < 4294967296). lia.
Defined.

Example wraps_at_word64 : amount_fee tt overflowing_inputs = Some (fw6 0).
Proof.
  rewrite amount_fee_value.
  change (Some (fw6 18446744073709551616) = Some (fw6 0)).
  exact (f_equal (@Some (tySem Word64)) (eq_sym (word_fromZ_mod 6 18446744073709551616))).
Qed.
