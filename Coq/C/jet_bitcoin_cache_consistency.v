(** A cache supplied independently must equal the projection of the
    particular raw transaction. Lengths alone say nothing about contents. *)
From Coq Require Import List.
Require Import Simplicity.Digest.
Require Import C.jet_bitcoin_raw_env C.jet_bitcoin_ext_prim.

Definition cache_corresponds (raw : raw_bitcoin_environment) (cached : ext_environment) : Prop :=
  exists Hpath, cached = project_raw_environment raw Hpath.

Theorem cache_agrees_on_primitives raw cached (HC : cache_corresponds raw cached)
    {A B} (p : BitcoinExt.t A B) a :
  BitcoinExt.sem p a cached = raw_ext_sem p a raw.
Proof.
  destruct HC as [Hpath ->]. apply bitcoin_ext_raw_projection.
Qed.

Theorem cache_rejects_wrong_hash raw cached :
  extTxid cached <> raw_transaction_id raw \/
  extInScriptHash cached <> map (fun i => byteStringHash (raw_redeemed_script i)) (raw_inputs raw) \/
  extInAnnexHash cached <> map (fun i => option_map byteStringHash (raw_annex i)) (raw_inputs raw) \/
  extInScriptSigHash cached <> map (fun i => byteStringHash (raw_script_sig i)) (raw_inputs raw) ->
  ~ cache_corresponds raw cached.
Proof.
  intros Hbad [Hpath ->].
  destruct Hbad as [H | [H | [H | H]]]; apply H; reflexivity.
Qed.

Theorem projected_cache_corresponds raw Hpath :
  cache_corresponds raw (project_raw_environment raw Hpath).
Proof. exists Hpath. reflexivity. Qed.
