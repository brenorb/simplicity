#!/usr/bin/env python3
"""Inventory every public C jet, without conflating helper proofs with coverage.

Equivalence and divergence entries point to frozen, audited public theorem types.
This script does not check proofs: run check-jets.sh for that. CSV lists every
declaration, including missing proofs, unregistered jets and legacy names.
"""
import argparse
import csv
import hashlib
import os
import re
import sys
from collections import Counter
from functools import lru_cache
from pathlib import Path

from importlib.util import module_from_spec, spec_from_file_location

sys.dont_write_bytecode = True
COQ = Path(__file__).resolve().parent
# The Nix proof derivations build an isolated Coq source tree. Supply the
# independently filtered, read-only C inventory there; normal checkouts need
# no override. Missing headers are an error, never silently reduced scope.
REPO = Path(os.environ.get("JET_C_REPO", COQ.parent))
HEADERS = {
    "core": "C/jets.h",
    "bitcoin": "C/bitcoin/bitcoinJets.h",
    "elements": "C/elements/elementsJets.h",
}
SPECIFICATIONS = {
    "core": "Haskell/Core/Simplicity/CoreJets.hs",
    "bitcoin": "Haskell/Simplicity/Bitcoin/Jets.hs",
    "elements": "Haskell/Simplicity/Elements/Jets.hs",
}


# Exact reviewed public boundaries outside the default translation unit/contracts.
RECOVERED_CONTRACTS = {'simplicity_asset_amount_hash': 'memcpy_model -> asset_elements_partial_local_spec '
                                 'f_simplicity_asset_amount_hash asset_amount_input_type '
                                 'sha256_ctx8_type (fun a => @elements_asset_amount_hash_spec '
                                 'optalg a).',
 'simplicity_calculate_asset': 'memcpy_model -> calculation_jet_local_spec '
                               'f_simplicity_calculate_asset (@calculate_asset_spec '
                               'Alg.CoreFunSem).',
 'simplicity_calculate_confidential_token': 'memcpy_model -> calculation_jet_local_spec '
                                            'f_simplicity_calculate_confidential_token '
                                            '(@calculate_confidential_token_spec Alg.CoreFunSem).',
 'simplicity_calculate_explicit_token': 'memcpy_model -> calculation_jet_local_spec '
                                        'f_simplicity_calculate_explicit_token '
                                        '(@calculate_explicit_token_spec Alg.CoreFunSem).',
 'simplicity_calculate_issuance_entropy': 'memcpy_model -> elements_entropy_local_spec '
                                          'f_simplicity_calculate_issuance_entropy (fun a => '
                                          '@calculate_issuance_entropy_spec Alg.CoreFunSem a).',
 'simplicity_fe_multiply': 'secp_jet_local_spec f_simplicity_fe_multiply (Ty.Prod (Word 8) (Word '
                           '8)) (Word 8) (@literal_fe_multiply Alg.CoreFunSem).',
 'simplicity_fe_multiply_beta': 'secp_jet_initialized_local_spec beta_initialized '
                                'f_simplicity_fe_multiply_beta (Word 8) (Word 8) '
                                '(@literal_fe_multiply_beta Alg.CoreFunSem).',
 'simplicity_fe_square': 'secp_jet_local_spec f_simplicity_fe_square (Word 8) (Word 8) '
                         '(@literal_fe_square Alg.CoreFunSem).',
 'simplicity_fe_square_root': 'secp_jet_local_spec f_simplicity_fe_square_root (Word 8) (Ty.Sum Ty.Unit (Word 8)) '
                              '(@literal_fe_square_root Simplicity.Alg.CoreFunSem).',
 'simplicity_decompress': 'secp_jet_local_spec f_simplicity_decompress '
                          '(Ty.Prod (Ty.Sum Ty.Unit Ty.Unit) (Word 8)) '
                          '(Ty.Sum Ty.Unit (Ty.Prod (Word 8) (Word 8))) '
                          '(@literal_decompress Simplicity.Alg.CoreFunSem).',
 'simplicity_ge_is_on_curve': 'secp_jet_local_spec f_simplicity_ge_is_on_curve '
                            '(Ty.Prod (Word 8) (Word 8)) (Ty.Sum Ty.Unit Ty.Unit) '
                            '(@literal_ge_is_on_curve Alg.CoreFunSem).',
 'simplicity_gej_x_equiv': 'secp_jet_local_spec f_simplicity_gej_x_equiv '
                          '(Ty.Prod (Word 8) (Ty.Prod (Ty.Prod (Word 8) (Word 8)) (Word 8))) '
                          '(Ty.Sum Ty.Unit Ty.Unit) (@literal_gej_x_equiv Alg.CoreFunSem).',
 'simplicity_gej_is_on_curve': 'secp_jet_local_spec f_simplicity_gej_is_on_curve '
                             '(Ty.Prod (Ty.Prod (Word 8) (Word 8)) (Word 8)) '
                             '(Ty.Sum Ty.Unit Ty.Unit) (@literal_gej_is_on_curve Alg.CoreFunSem).',
 'simplicity_gej_double': 'secp_jet_local_spec f_simplicity_gej_double '
                         '(Ty.Prod (Ty.Prod (Word 8) (Word 8)) (Word 8)) '
                         '(Ty.Prod (Ty.Prod (Word 8) (Word 8)) (Word 8)) '
                         '(@literal_gej_double Alg.CoreFunSem).',
 'simplicity_gej_rescale': 'secp_jet_local_spec f_simplicity_gej_rescale '
                            '(Ty.Prod (Ty.Prod (Ty.Prod (Word 8) (Word 8)) (Word 8)) (Word 8)) '
                            '(Ty.Prod (Ty.Prod (Word 8) (Word 8)) (Word 8)) '
                            '(@literal_gej_rescale Alg.CoreFunSem).',
 'simplicity_gej_add': 'secp_jet_local_spec f_simplicity_gej_add '
                      '(Ty.Prod (Ty.Prod (Ty.Prod (Word 8) (Word 8)) (Word 8)) '
                      '(Ty.Prod (Ty.Prod (Word 8) (Word 8)) (Word 8))) '
                      '(Ty.Prod (Ty.Prod (Word 8) (Word 8)) (Word 8)) '
                      '(@literal_gej_add Alg.CoreFunSem).',
 'simplicity_gej_ge_add': 'secp_jet_local_spec f_simplicity_gej_ge_add '
                         '(Ty.Prod (Ty.Prod (Ty.Prod (Word 8) (Word 8)) (Word 8)) (Ty.Prod (Word 8) (Word 8))) '
                         '(Ty.Prod (Ty.Prod (Word 8) (Word 8)) (Word 8)) '
                         '(@literal_gej_ge_add Alg.CoreFunSem).',
 'simplicity_gej_ge_equiv': 'secp_jet_local_spec f_simplicity_gej_ge_equiv '
                           '(Ty.Prod (Ty.Prod (Ty.Prod (Word 8) (Word 8)) (Word 8)) (Ty.Prod (Word 8) (Word 8))) '
                           '(Ty.Sum Ty.Unit Ty.Unit) (@literal_gej_ge_equiv Alg.CoreFunSem).',
 'simplicity_gej_equiv': 'secp_jet_local_spec f_simplicity_gej_equiv '
                        '(Ty.Prod (Ty.Prod (Ty.Prod (Word 8) (Word 8)) (Word 8)) '
                        '(Ty.Prod (Ty.Prod (Word 8) (Word 8)) (Word 8))) '
                        '(Ty.Sum Ty.Unit Ty.Unit) (@literal_gej_equiv Alg.CoreFunSem).',
 'simplicity_nonce_hash': 'memcpy_model -> nonce_elements_partial_local_spec '
                          'f_simplicity_nonce_hash nonce_hash_input_type sha256_ctx8_type (fun a '
                          '=> @nonce_hash_spec optalg a).',
 'simplicity_sha_256_block': 'sha_jet_local_spec f_simplicity_sha_256_block '
                               '(Ty.Prod Word256 Word512) Word256 '
                               '(@literal_sha_256_block Alg.CoreFunSem).',
 'simplicity_outpoint_hash': 'memcpy_model -> outpoint_elements_partial_local_spec '
                             'f_simplicity_outpoint_hash op_input_type sha256_ctx8_type (fun a => '
                             '@elements_outpoint_hash_spec optalg a).'}

# Literal context-add specializations; retain the whole assertion contract,
# exact input width, SHA-unit execution and explicit external memcpy premise.
for depth in range(10):
    size = 2 ** depth
    source_type = "(Word 3)" if depth == 0 else f"(Vector (Word 3) {depth})"
    program = "@literal_ctx8_add1 optalg" if depth == 0 else f"@literal_ctx8_addn {depth} optalg"
    RECOVERED_CONTRACTS[f"simplicity_sha_256_ctx_8_add_{size}"] = (
        f"memcpy_model -> sha_jet_partial_local_spec f_simplicity_sha_256_ctx_8_add_{size} "
        f"(Ty.Prod sha256_ctx8_type {source_type}) sha256_ctx8_type ({program}).")

RECOVERED_CONTRACTS.update({
    "simplicity_sha_256_ctx_8_add_buffer_511": (
        "memcpy_model -> sha_jet_partial_local_spec f_simplicity_sha_256_ctx_8_add_buffer_511 "
        "(Ty.Prod sha256_ctx8_type (buffer_type (Word 3) 8)) sha256_ctx8_type "
        "(@literal_ctx8_add_buffer 8 optalg)."),
    "simplicity_sha_256_ctx_8_finalize": (
        "memcpy_model -> sha_jet_partial_local_spec f_simplicity_sha_256_ctx_8_finalize "
        "sha256_ctx8_type (Word 8) (@literal_ctx8_finalize optalg)."),
    "simplicity_tapdata_init": (
        "memcpy_model -> sha_jet_local_spec_pre (fun m => sha_globals_ok m /\\ sha_tag_ok m) "
        "f_simplicity_tapdata_init Ty.Unit sha256_ctx8_type (@literal_tapdata_init Alg.CoreFunSem)."),
    "simplicity_bitcoin_build_tapleaf_simplicity": (
        "memcpy_model -> sha_jet_local_spec_pre sha_tapleaf_pre "
        "f_simplicity_bitcoin_build_tapleaf_simplicity (Word 8) (Word 8) "
        "(@literal_build_tapleaf Alg.CoreFunSem)."),
    "simplicity_bitcoin_build_tapbranch": (
        "memcpy_model -> sha_jet_local_spec_pre sha_tapbranch_pre "
        "f_simplicity_bitcoin_build_tapbranch (Word 9) (Word 8) "
        "(@literal_build_tapbranch Alg.CoreFunSem)."),
    "simplicity_bitcoin_outpoint_hash": (
        "memcpy_model -> sha_jet_partial_local_spec f_simplicity_bitcoin_outpoint_hash "
        "(Ty.Prod sha256_ctx8_type (Ty.Prod (Word 8) (Word 5))) sha256_ctx8_type "
        "(@literal_bitcoin_outpoint_hash optalg)."),
    "simplicity_bitcoin_annex_hash": (
        "memcpy_model -> sha_jet_partial_local_spec f_simplicity_bitcoin_annex_hash "
        "(Ty.Prod sha256_ctx8_type (Ty.Sum Ty.Unit (Word 8))) sha256_ctx8_type "
        "(@literal_bitcoin_annex_hash optalg)."),
    "simplicity_bitcoin_tappath_hash": (
        "application_jet_local_spec_sep f_simplicity_bitcoin_tappath_hash bitcoin_ge raw_bitcoin_environment "
        "Ty.Unit Word256 (raw_env_rep (hash_getter_rep (fun e => words_hash_of 5 3 (tappath_of e)) 8 40 176)) "
        "(fun a environment => @literal_bitcoin_tappath_hash raw_fullalg a environment)."),
})

for stem, depth, offset in [
        ("output_values", 3, 16), ("input_values", 3, 144),
        ("output_scripts", 5, 48), ("input_scripts", 5, 176),
        ("input_sequences", 2, 240), ("input_script_sigs", 5, 304)]:
    RECOVERED_CONTRACTS[f"simplicity_bitcoin_{stem}_hash"] = (
        f"application_jet_local_spec_sep f_simplicity_bitcoin_{stem}_hash bitcoin_ge raw_bitcoin_environment "
        f"Ty.Unit Word256 (raw_env_rep (hash_getter_rep (fun e => words_hash_of {depth} 5 ({stem}_of e)) 0 {offset} 432)) "
        f"(fun a environment => @literal_bitcoin_{stem}_hash raw_fullalg a environment).")

for stem in ["output", "input_utxo"]:
    RECOVERED_CONTRACTS[f"simplicity_bitcoin_{stem}_hash"] = (
        f"memcpy_model -> application_jet_local_spec_sep f_simplicity_bitcoin_{stem}_hash sha_ge raw_bitcoin_environment "
        f"(Word 5) (Ty.Sum Ty.Unit (Word 8)) (raw_env_rep {stem}_hash_rep) "
        f"(fun a environment => @literal_bitcoin_{stem}_hash raw_fullalg a environment).")

RECOVERED_CONTRACTS["simplicity_bitcoin_sig_all_hash"] = (
    "application_jet_local_spec_sep f_simplicity_bitcoin_sig_all_hash bitcoin_ge raw_bitcoin_environment "
    "Ty.Unit Word256 (raw_env_rep (env_hash_rep sig_all_hash_of 16)) "
    "(fun a environment => @literal_bitcoin_sig_all_hash raw_fullalg a environment).")

for stem, offset in [("outputs", 80), ("input_utxos", 208), ("tx", 368)]:
    RECOVERED_CONTRACTS[f"simplicity_bitcoin_{stem}_hash"] = (
        f"application_jet_local_spec_sep f_simplicity_bitcoin_{stem}_hash bitcoin_ge raw_bitcoin_environment "
        f"Ty.Unit Word256 (raw_env_rep (hash_getter_rep {stem}_hash_of 0 {offset} 432)) "
        f"(fun a environment => @literal_bitcoin_{stem}_hash raw_fullalg a environment).")

for stem, offset in [("tapleaf", 8), ("tap_env", 72)]:
    RECOVERED_CONTRACTS[f"simplicity_bitcoin_{stem}_hash"] = (
        f"application_jet_local_spec_sep f_simplicity_bitcoin_{stem}_hash bitcoin_ge raw_bitcoin_environment "
        f"Ty.Unit Word256 (raw_env_rep (hash_getter_rep {stem}_hash_of 8 {offset} 176)) "
        f"(fun a environment => @literal_bitcoin_{stem}_hash raw_fullalg a environment).")

RECOVERED_CONTRACTS["simplicity_bitcoin_input_hash"] = (
    "memcpy_model -> application_jet_local_spec_sep f_simplicity_bitcoin_input_hash sha_ge raw_bitcoin_environment "
    "(Word 5) (Ty.Sum Ty.Unit (Word 8)) (raw_env_rep input_hash_rep) "
    "(fun a environment => @literal_bitcoin_input_hash raw_fullalg a environment).")

for stem, k, w, ptr, offset, size in [
    ("output_scripts", 5, 5, 0, 88, 760),
    ("output_range_proofs", 5, 5, 0, 120, 760),
    ("output_surjection_proofs", 5, 5, 0, 152, 760),
    ("input_scripts", 5, 5, 0, 280, 760),
    ("input_sequences", 2, 5, 0, 344, 760),
    ("input_script_sigs", 5, 5, 0, 408, 760),
    ("tappath", 5, 3, 8, 40, 176),
]:
    RECOVERED_CONTRACTS[f"simplicity_{stem}_hash"] = (
        f"application_jet_local_spec_sep f_simplicity_{stem}_hash elements_ge Elements.env Ty.Unit Word256 "
        f"(hash_getter_rep (fun e => elements_words_hash_of {k} {w} (elements_{stem}_words e)) {ptr} {offset} {size}) "
        f"(fun a environment => @literal_elements_{stem}_hash elements_hash_alg a environment).")

for stem, ptr, offset, size in [
    ("input_outpoints", 0, 216, 760), ("input_annexes", 0, 376, 760), ("inputs", 0, 440, 760),
    ("tapleaf", 8, 8, 176), ("tap_env", 8, 72, 176),
    ("issuance_range_proofs", 0, 536, 760), ("output_nonces", 0, 56, 760),
    ("output_amounts", 0, 24, 760), ("input_amounts", 0, 248, 760),
    ("outputs", 0, 184, 760), ("input_utxos", 0, 312, 760),
    ("issuance_blinding_entropy", 0, 568, 760),
    ("issuance_asset_amounts", 0, 472, 760), ("issuance_token_amounts", 0, 504, 760),
    ("issuances", 0, 600, 760),
    ("tx", 0, 632, 760),
]:
    RECOVERED_CONTRACTS[f"simplicity_{stem}_hash"] = (
        f"application_jet_local_spec_sep f_simplicity_{stem}_hash elements_ge Elements.env Ty.Unit Word256 "
        f"(hash_getter_rep elements_{stem}_hash_of {ptr} {offset} {size}) "
        f"(fun a environment => @literal_elements_{stem}_hash elements_hash_alg a environment).")

RECOVERED_CONTRACTS["simplicity_issuance"] = (
    "application_jet_local_spec_sep f_simplicity_issuance elements_ge Elements.env Word32 issuance_status_type "
    "(indexed_ptr_rep (fun e => sigTxIn (Elements.envTx e)) issuance_status_enum_rep 544 0 0 696) "
    "(fun a environment => @elements_issuance_status_spec (PrimitivePrimSem option_Monad_Zero) a environment).")

for stem, offset in [("entropy", 72), ("asset", 168), ("token", 200)]:
    RECOVERED_CONTRACTS[f"simplicity_issuance_{stem}"] = (
        f"application_jet_local_spec_sep f_simplicity_issuance_{stem} elements_ge Elements.env Word32 issuance_digest_option "
        f"(indexed_ptr_rep (fun e => sigTxIn (Elements.envTx e)) (computed_issuance_hash_rep {offset} issuance_{stem}_of_input) 544 0 0 696) "
        f"(fun a environment => @literal_elements_issuance_{stem} (PrimitivePrimSem option_Monad_Zero) a environment).")

RECOVERED_CONTRACTS["simplicity_annex_hash"] = (
    "memcpy_model -> nonce_elements_partial_local_spec f_simplicity_annex_hash "
    "(Ty.Prod sha256_ctx8_type (Ty.Sum Ty.Unit (Word 8))) sha256_ctx8_type "
    "(@literal_bitcoin_annex_hash optalg).")

RECOVERED_CONTRACTS["simplicity_sig_all_hash"] = (
    "application_jet_local_spec_sep f_simplicity_sig_all_hash elements_ge Elements.env Ty.Unit Word256 "
    "(elements_direct_hash_rep elements_sig_all_hash_of 48) "
    "(fun a environment => @literal_elements_sig_all_hash elements_hash_alg a environment).")

RECOVERED_CONTRACTS["simplicity_input_utxo_hash"] = (
    "memcpy_model -> application_jet_local_spec_sep f_simplicity_input_utxo_hash elements_ge Elements.env "
    "Word32 (Ty.Sum Ty.Unit Word256) elements_input_utxo_hash_rep "
    "(fun a environment => @literal_elements_input_utxo_hash elements_hash_alg a environment).")

RECOVERED_CONTRACTS["simplicity_output_hash"] = (
    "memcpy_model -> application_jet_local_spec_sep f_simplicity_output_hash elements_ge Elements.env "
    "Word32 (Ty.Sum Ty.Unit Word256) elements_output_hash_rep "
    "(fun a environment => @literal_elements_output_hash elements_hash_alg a environment).")

RECOVERED_CONTRACTS["simplicity_input_hash"] = (
    "memcpy_model -> application_jet_local_spec_sep f_simplicity_input_hash elements_ge Elements.env "
    "Word32 (Ty.Sum Ty.Unit Word256) elements_single_input_hash_rep "
    "(fun a environment => @literal_elements_single_input_hash elements_hash_alg a environment).")

RECOVERED_CONTRACTS["simplicity_issuance_hash"] = (
    "memcpy_model -> application_jet_local_spec_sep f_simplicity_issuance_hash elements_ge Elements.env "
    "Word32 (Ty.Sum Ty.Unit Word256) elements_single_issuance_hash_rep "
    "(fun a environment => @literal_elements_single_issuance_hash elements_hash_alg a environment).")

for stem, depth in [("leaf", 8), ("branch", 9)]:
    function = "simplicity_build_tap" + stem + ("_simplicity" if stem == "leaf" else "")
    RECOVERED_CONTRACTS[function] = (
        f"memcpy_model -> elements_sha_local_spec_pre el_sha_tap{stem}_pre f_{function} "
        f"(Word {depth}) (Word 8) (@literal_elements_build_tap{stem} Alg.CoreFunSem).")

for stem, offset in [("input_outpoints", 112), ("input_annexes", 272), ("inputs", 336)]:
    RECOVERED_CONTRACTS[f"simplicity_bitcoin_{stem}_hash"] = (
        f"application_jet_local_spec_sep f_simplicity_bitcoin_{stem}_hash bitcoin_ge raw_bitcoin_environment "
        f"Ty.Unit Word256 (raw_env_rep (hash_getter_rep {stem}_hash_of 0 {offset} 432)) "
        f"(fun a environment => @literal_bitcoin_{stem}_hash raw_fullalg a environment).")


# Reported specification mismatches: reported, never corrected. The entry is
# the UNCHANGED literal contract on every input outside an exactly defined,
# decidable mismatch set; the report and the whole-domain theorems describing
# that set are required, and the entry is counted and printed separately.
# Explicit external-library models. Each is a named premise about CompCert's
# abstract external_functions_sem for one libc/compiler call, approved for
# conditional coverage and counted separately from direct proofs.
LIBRARY_MODELS = ("memcpy_model", "ctz_model", "memset_model", "memcmp_model")

# Open SHA-256-dependent properties of a jet's own specification. Each jet
# conditioned on one has a checked exact reduction (agreement everywhere iff
# the property, or divergence at every counterexample) and a reported predicate
# mismatch; the property is a visible premise, never an axiom, and is counted
# separately from the library models. Approved by the user on 2026-11-01.
OPEN_HASH_PROPERTIES = ("empty_script_digest_unique", "hash_to_curve_accepted_finite")


def library_condition(body):
    """All explicit leading premises (approved library models, then open hash
    properties), in declaration order."""
    models = []
    rest = body.lstrip()
    pattern = r"(" + "|".join(LIBRARY_MODELS + OPEN_HASH_PROPERTIES) + r")\s*->\s*"
    while match := re.match(pattern, rest):
        models.append(match[1])
        rest = rest[match.end():]
    return "+".join(models)


def condition_models(condition):
    """Model membership for conditional counts; one jet can use several."""
    return tuple(model for model in condition.split("+") if model in LIBRARY_MODELS)


def condition_properties(condition):
    """Open hash-property premises of a conditional entry."""
    return tuple(prop for prop in condition.split("+") if prop in OPEN_HASH_PROPERTIES)


# Original CTZ-dependent secp callers: full initialized contracts whose only
# extra premise is the approved ctz_model.
_CTZ_JETS = {
    "simplicity_fe_invert": "modinfo_fe_state f_simplicity_fe_invert (Word 8) (Word 8) "
                            "(@literal_fe_invert Alg.CoreFunSem).",
    "simplicity_scalar_invert": "modinfo_scalar_initialized f_simplicity_scalar_invert (Word 8) (Word 8) "
                                "(@literal_scalar_invert Alg.CoreFunSem).",
    "simplicity_gej_normalize": "modinfo_fe_state f_simplicity_gej_normalize "
                                "(Ty.Prod (Ty.Prod Word256 Word256) Word256) "
                                "(Ty.Sum Ty.Unit (Ty.Prod Word256 Word256)) "
                                "(@literal_gej_normalize Alg.CoreFunSem).",
    "simplicity_gej_y_is_odd": "modinfo_fe_state f_simplicity_gej_y_is_odd "
                               "(Ty.Prod (Ty.Prod Word256 Word256) Word256) Bit "
                               "(@literal_gej_y_is_odd Alg.CoreFunSem).",
    "simplicity_swu": "swu_startup f_simplicity_swu (Word 8) (Ty.Prod (Word 8) (Word 8)) "
                      "(@literal_swu Alg.CoreFunSem).",
}
for _name, _tail in _CTZ_JETS.items():
    RECOVERED_CONTRACTS[_name] = "ctz_model -> secp_jet_initialized_local_spec " + _tail

# wNAF memset-dependent secp callers: full initialized contracts whose only
# extra premise is the approved memset_model.
_MEMSET_JETS = {
    "simplicity_off_curve_linear_combination_1": "linear_startup f_simplicity_off_curve_linear_combination_1 "
                                               "literal_strauss_args literal_table_gej "
                                               "(@literal_off_curve_linear_combination_1 Alg.CoreFunSem).",
    "simplicity_off_curve_scale": "scale_startup f_simplicity_off_curve_scale "
                                  "(Ty.Prod (Word 8) literal_table_gej) literal_table_gej "
                                  "(@literal_off_curve_scale Alg.CoreFunSem).",
    "simplicity_generate": "generator_startup f_simplicity_generate Word256 "
                           "(Ty.Prod (Ty.Prod Word256 Word256) Word256) "
                           "(@literal_generate Alg.CoreFunSem).",
}
for _name, _tail in _MEMSET_JETS.items():
    RECOVERED_CONTRACTS[_name] = "memset_model -> secp_jet_initialized_local_spec " + _tail

# Assertion callers also prove the actual failure return on every rejected
# input. A success-only contract is not an accepted boundary for these jets.
_MEMSET_PARTIAL_JETS = {
    "simplicity_point_verify_1": "linear_startup f_simplicity_point_verify_1 "
                                 "literal_point_verify_args Ty.Unit "
                                 "(@literal_point_verify (Alg.AssertionSem option_Monad_Zero)).",
    "simplicity_linear_verify_1": "linear_startup f_simplicity_linear_verify_1 "
                                  "literal_linear_verify_args Ty.Unit "
                                  "(@literal_linear_verify (Alg.AssertionSem option_Monad_Zero)).",
    "simplicity_linear_combination_1": "linear_startup f_simplicity_linear_combination_1 "
                                     "literal_strauss_args literal_table_gej "
                                     "(@literal_checked_linear (Alg.AssertionSem option_Monad_Zero)).",
    "simplicity_scale": "checked_scale_startup f_simplicity_scale "
                        "(Ty.Prod (Word 8) literal_table_gej) literal_table_gej "
                        "(@literal_checked_scale (Alg.AssertionSem option_Monad_Zero)).",
}
for _name, _tail in _MEMSET_PARTIAL_JETS.items():
    RECOVERED_CONTRACTS[_name] = "memset_model -> secp_jet_initialized_partial_local_spec " + _tail


# Full original BIP340 public wrapper, including every rejected input and
# initialization/preservation of its curve/modulus/SHA globals. The exact
# boundary retains all three existing explicit helper models.
RECOVERED_CONTRACTS["simplicity_bip_0340_verify"] = (
    "memcpy_model ->memset_model ->ctz_model -> "
    "secp_jet_initialized_partial_local_spec schnorr_startup f_simplicity_bip_0340_verify "
    "literal_bip0340_args Ty.Unit "
    "(@literal_bip0340_verify (Alg.AssertionSem option_Monad_Zero)).")

# The standard Signature hash and original CheckSig public wrapper, including
# every rejection and actual initialized Signature/curve/modulus/SHA state.
RECOVERED_CONTRACTS["simplicity_check_sig_verify"] = (
    "memcpy_model ->memset_model ->ctz_model -> "
    "secp_jet_initialized_partial_local_spec checksig_startup f_simplicity_check_sig_verify "
    "literal_checksig_args Ty.Unit "
    "(@literal_checksig_verify (Alg.AssertionSem option_Monad_Zero)).")


# Complete Bitcoin TapTweak wrapper, including every assertion rejection and
# actual initialized tag/curve/modulus/SHA state. Keep all helper models explicit.
RECOVERED_CONTRACTS["simplicity_bitcoin_build_taptweak"] = (
    "memcpy_model ->memset_model ->ctz_model -> "
    "secp_jet_initialized_partial_local_spec taptweak_ready f_simplicity_bitcoin_build_taptweak "
    "(Word 9) (Word 8) (@literal_taptweak (Alg.AssertionSem option_Monad_Zero)).")

# Whole frozen Elements wrapper in the actual CompCert-linked program.
# Its shared literal assertion is instantiated with the Elements tag IV.
RECOVERED_CONTRACTS["simplicity_build_taptweak"] = (
    "memcpy_model ->memset_model ->ctz_model -> "
    "jet_initialized_partial_local_spec_at elements_taptweak_ge elements_taptweak_runtime_ready C.jets_elements.f_simplicity_build_taptweak "
    "(Word 9) (Word 8) (@literal_taptweak_at elements_taptweak_iv_word (Alg.AssertionSem option_Monad_Zero)).")


# Canonical contracts conditional on an open SHA-256 property, with every
# library premise explicit. See CONDITIONAL_PROPERTY_EVIDENCE below.
RECOVERED_CONTRACTS["simplicity_output_is_fee"] = (
    "empty_script_digest_unique -> "
    "application_jet_local_spec_sep f_simplicity_output_is_fee elements_ge Elements.env Word32 "
    "(Ty.Sum Ty.Unit (Ty.Sum Ty.Unit Ty.Unit)) "
    "(indexed_ptr_rep (fun e => sigTxOut (Elements.envTx e)) processed_fee_rep 248 0 8 704) "
    "(fun a environment => @elements_output_is_fee_spec (PrimitivePrimSem option_Monad_Zero) a environment).")
RECOVERED_CONTRACTS["simplicity_total_fee"] = (
    "memcmp_model -> empty_script_digest_unique -> "
    "application_jet_local_spec_sep f_simplicity_total_fee elements_ge Elements.env Word256 Word64 "
    "total_fee_env_rep "
    "(fun a environment => @elements_total_fee_spec (PrimitivePrimSem option_Monad_Zero) a environment).")
RECOVERED_CONTRACTS["simplicity_hash_to_curve"] = (
    "memcpy_model -> ctz_model -> hash_to_curve_accepted_finite -> "
    "secp_jet_initialized_partial_local_spec hash_ready f_simplicity_hash_to_curve (Word 8) "
    "(Ty.Prod (Word 8) (Word 8)) (@literal_hash_to_curve (Alg.AssertionSem option_Monad_Zero)).")


REPORTED_MISMATCH_CONTRACTS = {
    "simplicity_gej_ge_add_ex": {
        "contract": "secp_jet_local_spec_on (fun a => ~gej_ge_add_ex_ratio_mismatch a) "
                    "f_simplicity_gej_ge_add_ex gej_ge_add_ex_literal.",
        "definitions": (
            "Definition gej_ge_add_ex_literal (a : Ty.tySem gej_ge_add_ex_input) := "
            "@literal_gej_ge_add_ex Alg.CoreFunSem a.",
            "Definition gej_ge_add_ex_ratio_mismatch (a : Ty.tySem gej_ge_add_ex_input) : Prop := "
            "feP <= @toZ (WordToZ 8) (fst (gej_ge_add_ex_literal a)).",
        ),
        "evidence": ("gej_ge_add_ex_normalized_local_spec", "gej_ge_add_ex_mismatch_domain"),
        "report": "C/JET_SECP_RATIO_MISMATCHES.md",
        "summary": "literal ratio differs from C only when the equal-point branch returns an "
                   "unreduced input Y word (C writes its normalization)",
    },
}

# A restricted equivalence or a native observation is not a divergence proof.
# Count a negative result only at its exact audited whole-public boundary.
DIVERGENCE_CONTRACTS = {
    "simplicity_gej_ge_add_ex": {
        "module": "C.jet_secp_mixed_ex_refutation",
        "theorem": "gej_ge_add_ex_not_literal_local_spec",
        "contract": "~secp_jet_local_spec f_simplicity_gej_ge_add_ex "
                    "(Ty.Prod (Ty.Prod (Ty.Prod (Word 8) (Word 8)) (Word 8)) (Ty.Prod (Word 8) (Word 8))) "
                    "(Ty.Prod (Word 8) (Ty.Prod (Ty.Prod (Word 8) (Word 8)) (Word 8))) "
                    "(@literal_gej_ge_add_ex Simplicity.Alg.CoreFunSem).",
        "report": "C/JET_SECP_RATIO_MISMATCHES.md",
    },
}


# Evidence required for every entry conditioned on an open hash property: the
# checked exact reduction/divergence theorem, the property's definition and the
# mismatch report naming both. The property is neither proved nor refuted.
CONDITIONAL_PROPERTY_EVIDENCE = {
    "simplicity_output_is_fee": {
        "module": "C.jet_elements_output_is_fee_compare",
        "theorem": "fee_results_agree_everywhere_iff",
        "property": "empty_script_digest_unique",
        "report": "C/JET_ELEMENTS_FEE_MISMATCHES.md",
        "summary": "C classifies a fee by an empty script, the specification by the "
                   "script's SHA-256 digest equal to SHA-256 of the empty string",
    },
    "simplicity_total_fee": {
        "module": "C.jet_elements_total_fee_compare",
        "theorem": "total_fee_results_agree_everywhere_iff",
        "property": "empty_script_digest_unique",
        "report": "C/JET_ELEMENTS_FEE_MISMATCHES.md",
        "summary": "C sums outputs with an empty script, the specification outputs whose "
                   "script digest equals SHA-256 of the empty string",
    },
    "simplicity_hash_to_curve": {
        "module": "C.jet_secp_hash_to_curve_reduction",
        "theorem": "hash_to_curve_differs_if_infinite",
        "property": "hash_to_curve_accepted_finite",
        "report": "C/JET_SECP_HASH_TO_CURVE_MISMATCHES.md",
        "summary": "C succeeds when the two SWU points of a key sum to infinity, "
                   "the specification fails",
    },
}


def property_conditions(jets):
    """Validate every hash-property-conditional entry against its evidence."""
    audited = {tuple(row) for row in records(COQ / "C/jet_public_theorems.txt", 2)}
    rows = {row["function"]: row for row in jets}
    conditioned = {row["function"] for row in jets if condition_properties(row["condition"])}
    if conditioned != set(CONDITIONAL_PROPERTY_EVIDENCE):
        raise ValueError("hash-property-conditional entries without exact-reduction evidence: "
                         + ", ".join(sorted(conditioned ^ set(CONDITIONAL_PROPERTY_EVIDENCE))))
    result = []
    for name, entry in CONDITIONAL_PROPERTY_EVIDENCE.items():
        if name not in rows:
            raise ValueError(f"hash-property evidence for unknown jet: {name}")
        if condition_properties(rows[name]["condition"]) != (entry["property"],):
            raise ValueError(f"conditional entry does not state its open property: {name}")
        module, theorem = entry["module"], entry["theorem"]
        if (module, theorem) not in audited:
            raise ValueError(f"exact reduction not publicly audited: {module}.{theorem}")
        code = checked_source_code((COQ / (module.replace(".", "/") + ".v")).read_text())
        if not re.search(rf"\b(?:Theorem|Lemma)\s+{re.escape(theorem)}\b", code):
            raise ValueError(f"exact reduction theorem missing: {module}.{theorem}")
        if not re.search(rf"\bDefinition\s+{re.escape(entry['property'])}\b", code + "".join(
                checked_source_code(path.read_text()) for path in (COQ / "C").glob("jet_*.v")
                if entry["property"] in path.read_text())):
            raise ValueError(f"open property is not a definition: {entry['property']}")
        report = (COQ / entry["report"]).read_text()
        if f"{module}.{theorem}" not in report or rows[name]["proof"] not in report:
            raise ValueError(f"conditional entry and its evidence not documented in {entry['report']}: {name}")
        result.append((name, entry))
    return result


def records(path, fields):
    result = []
    for number, line in enumerate(path.read_text().splitlines(), 1):
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        row = line.split()
        if len(row) != fields:
            raise ValueError(f"{path}:{number}: expected {fields} fields")
        result.append(row)
    return result


def declarations(source):
    source = re.sub(r"/\*.*?\*/|//[^\n]*", "", source, flags=re.S)
    decls = re.findall(r"\bbool\s+(simplicity_\w+)\s*\(([^;{}]*)\)\s*;", source)
    names = []
    for name, args in decls:
        args = re.sub(r"\s+", "", args)
        if args != "frameItem*dst,frameItemsrc,consttxEnv*env":
            raise ValueError(f"unexpected public jet signature for {name}: {args}")
        names.append(name)
    return names


def top_level_connectives(statement):
    depth = 0
    arrows = []
    for token in re.finditer(r"<->|->|/\\|\\/|[(){}\[\]]", statement):
        if token[0] in "({[":
            depth += 1
        elif token[0] in ")}]":
            depth -= 1
        elif depth == 0:
            arrows.append(token.start())
    if depth != 0:
        raise ValueError("unbalanced public theorem statement")
    return arrows


@lru_cache(maxsize=256)
def checked_source_code(source):
    # Cache by exact source contents: changed fixtures always get parsed again.
    scanner_spec = spec_from_file_location("jet_scanner", Path(__file__).resolve().parent / "scan-jet-proofs.py")
    scanner = module_from_spec(scanner_spec)
    scanner_spec.loader.exec_module(scanner)
    return scanner.code_only(source)


def inventory():
    jets = {}
    for family, header in HEADERS.items():
        for name in declarations((REPO / header).read_text()):
            if name in jets:
                raise ValueError(f"duplicate public jet: {name}")
            jets[name] = {"family": family, "function": name, "header": header,
                          "specification_catalog": SPECIFICATIONS[family],
                          "registrations": [], "proof": "", "condition": "",
                          "divergence_proof": ""}
    for application in ("bitcoin", "elements"):
        registry = REPO / f"C/{application}/primitiveJetNode.inc"
        source = registry.read_text()
        nodes = re.findall(r"\[(\w+)\]\s*=\s*\{(.*?)\n\}", source, re.S)
        parsed_functions = []
        for identifier, body in nodes:
            match = re.search(r"\.jet\s*=\s*(simplicity_\w+)", body)
            if not match:
                raise ValueError(f"unparsed jet node: {registry}:{identifier}")
            name = match[1]
            if name not in jets:
                raise ValueError(f"registered jet lacks public declaration: {name}")
            jets[name]["registrations"].append(f"{application}:{identifier}")
            parsed_functions.append(name)
        if Counter(parsed_functions) != Counter(re.findall(r"\.jet\s*=\s*(simplicity_\w+)", source)):
            raise ValueError(f"registry parser missed entries: {registry}")
    audited = {tuple(row) for row in records(COQ / "C/jet_public_theorems.txt", 2)}
    for name, module, theorem in records(COQ / "C/jet_coverage.tsv", 3):
        if name not in jets:
            raise ValueError(f"proof entry for unknown jet: {name}")
        if jets[name]["proof"]:
            raise ValueError(f"duplicate coverage entry: {name}")
        if (module, theorem) not in audited:
            raise ValueError(f"coverage theorem not publicly audited: {module}.{theorem}")
        code = checked_source_code((COQ / (module.replace(".", "/") + ".v")).read_text())
        statement = re.search(rf"\b(?:Theorem|Lemma|Corollary)\s+{re.escape(theorem)}\s*:(.*?)\bProof\.", code, re.S)
        if name in REPORTED_MISMATCH_CONTRACTS:
            entry = REPORTED_MISMATCH_CONTRACTS[name]
            compact = lambda text: re.sub(r"\s+", "", text)
            body = statement[1].strip() if statement else ""
            if compact(body) != compact(entry["contract"]):
                raise ValueError(f"coverage entry is not a direct canonical jet theorem: {module}.{theorem}")
            for definition in entry["definitions"]:
                if compact(definition) not in compact(code):
                    raise ValueError(f"reported-mismatch definition changed: {module}: {definition}")
            for evidence in entry["evidence"]:
                if (module, evidence) not in audited:
                    raise ValueError(f"reported-mismatch evidence not publicly audited: {module}.{evidence}")
            report = COQ / entry["report"]
            if not report.exists() or any(f"{module}.{t}" not in report.read_text()
                                          for t in (theorem,) + entry["evidence"]):
                raise ValueError(f"reported mismatch not documented in {entry['report']}: {name}")
            jets[name]["proof"] = f"{module}.{theorem}"
            jets[name]["condition"] = "reported_mismatch"
            continue
        if name in RECOVERED_CONTRACTS:
            body = statement[1].strip() if statement else ""
            compact = lambda text: re.sub(r"\s+", "", text)
            if compact(body) != compact(RECOVERED_CONTRACTS[name]):
                raise ValueError(f"coverage entry is not a direct canonical jet theorem: {module}.{theorem}")
            jets[name]["proof"] = f"{module}.{theorem}"
            jets[name]["condition"] = library_condition(body)
            continue
        # Application functions execute in their own linked global environment,
        # not the core ge0. Counting a core contract for them would lose the
        # physical/logical primitive-environment correspondence.
        family = jets[name]["family"]
        if family == "core":
            # Copy-family contracts retain an explicit library model;
            # record these separately from direct execution proofs.
            contract = (rf"\b(?:jet_local_spec|jet_partial_local_spec)\s+f_{re.escape(name)}\b|"
                        rf"\bmemcpy_model\s*->\s*jet_separated_local_spec\s+f_{re.escape(name)}\b")
            if name in {"simplicity_fe_normalize", "simplicity_fe_is_odd", "simplicity_fe_is_zero", "simplicity_fe_negate", "simplicity_fe_add", "simplicity_gej_infinity", "simplicity_gej_is_infinity", "simplicity_gej_negate", "simplicity_ge_negate", "simplicity_scalar_is_zero", "simplicity_scalar_normalize", "simplicity_scalar_negate", "simplicity_scalar_add", "simplicity_scalar_multiply", "simplicity_scalar_square"}:
                # This reviewed whole-function contract executes in the
                # original secp translation unit. Its full frame contract and
                # literal canonical specialization have their own source gate.
                contract = rf"\bsecp_jet_local_spec\s+f_{re.escape(name)}\b"
            elif name == "simplicity_scalar_multiply_lambda":
                # Named initialized-global contract; never arbitrary Ready.
                contract = (r"\bsecp_jet_initialized_local_spec\s+scalar_lambda_initialized\s+"
                            r"f_simplicity_scalar_multiply_lambda\s+\(Word\s+8\)\s+\(Word\s+8\)\s+"
                            r"\(@canonical_scalar_multiply_lambda\s+Alg\.CoreFunSem\)\s*\.$")
        elif family == "bitcoin":
            contract = (rf"\b(?:application_jet_local_spec|application_jet_partial_spec)\s+f_{re.escape(name)}\s+"
                        r"bitcoin_ge\s+Bitcoin\.env\b|"
                        rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                        r"bitcoin_ge\s+(?:Bitcoin\.env|raw_bitcoin_environment)\b")
        else:
            # Only these fifty-eight selected correspondences have a reviewed
            # literal target, environment relation and whole-C-contract gate.
            if name in {"simplicity_input_script_hash", "simplicity_input_script_sig_hash", "simplicity_issuance_asset_proof", "simplicity_issuance_token_proof"}:
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Word32\s+\(Ty\.Sum\s+Ty\.Unit\s+Word256\)")
            elif name in {"simplicity_current_script_hash", "simplicity_current_script_sig_hash", "simplicity_current_issuance_asset_proof", "simplicity_current_issuance_token_proof"}:
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Ty\.Unit\s+Word256\b")
            elif name in {"simplicity_input_annex_hash", "simplicity_reissuance_blinding", "simplicity_new_issuance_contract", "simplicity_reissuance_entropy"}:
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Word32\s+\(Ty\.Sum\s+Ty\.Unit\s+\(Ty\.Sum\s+Ty\.Unit\s+Word256\)\)")
            elif name in {"simplicity_current_annex_hash", "simplicity_current_reissuance_blinding", "simplicity_current_new_issuance_contract", "simplicity_current_reissuance_entropy"}:
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Ty\.Unit\s+\(Ty\.Sum\s+Ty\.Unit\s+Word256\)")
            elif name == "simplicity_input_prev_outpoint":
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Word32\s+\(Ty\.Sum\s+Ty\.Unit\s+\(Ty\.Prod\s+Word256\s+Word32\)\)")
            elif name == "simplicity_current_prev_outpoint":
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Ty\.Unit\s+\(Ty\.Prod\s+Word256\s+Word32\)")
            elif name in {"simplicity_output_script_hash", "simplicity_output_surjection_proof", "simplicity_output_range_proof"}:
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Word32\s+\(Ty\.Sum\s+Ty\.Unit\s+Word256\)")
            elif name == "simplicity_internal_key":
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Ty\.Unit\s+Word256\b")
            elif name == "simplicity_tappath":
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Word8\s+\(Ty\.Sum\s+Ty\.Unit\s+Word256\)")
            elif name == "simplicity_lbtc_asset":
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Ty\.Unit\s+Word256\b")
            elif name in {"simplicity_broken_do_not_use_tx_lock_distance", "simplicity_broken_do_not_use_tx_lock_duration"}:
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Ty\.Unit\s+Word16\b")
            elif name in {"simplicity_broken_do_not_use_check_lock_distance", "simplicity_broken_do_not_use_check_lock_duration"}:
                contract = (rf"\bapplication_jet_partial_spec\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Word16\s+Ty\.Unit\b")
            elif name == "simplicity_output_nonce":
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Word32\s+"
                            r"\(Ty\.Sum\s+Ty\.Unit\s+\(Ty\.Sum\s+Ty\.Unit\s+ConfNonce\)\)")
            elif name in {"simplicity_input_asset", "simplicity_output_asset"}:
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Word32\s+\(Ty\.Sum\s+Ty\.Unit\s+AssetConf\)")
            elif name == "simplicity_current_asset":
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Ty\.Unit\s+AssetConf\b")
            elif name in {"simplicity_input_amount", "simplicity_output_amount"}:
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Word32\s+\(Ty\.Sum\s+Ty\.Unit\s+AmountPair\)")
            elif name == "simplicity_current_amount":
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Ty\.Unit\s+AmountPair\b")
            elif name == "simplicity_issuance_asset_amount":
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Word32\s+\(Ty\.Sum\s+Ty\.Unit\s+\(Ty\.Sum\s+Ty\.Unit\s+ConfAmount\)\)")
            elif name == "simplicity_current_issuance_asset_amount":
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Ty\.Unit\s+\(Ty\.Sum\s+Ty\.Unit\s+ConfAmount\)")
            elif name == "simplicity_issuance_token_amount":
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Word32\s+\(Ty\.Sum\s+Ty\.Unit\s+\(Ty\.Sum\s+Ty\.Unit\s+ConfAmount\)\)")
            elif name == "simplicity_current_issuance_token_amount":
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Ty\.Unit\s+\(Ty\.Sum\s+Ty\.Unit\s+ConfAmount\)")
            elif name == "simplicity_output_null_datum":
                # Explicit contextual family: separated represented BM frames,
                # not the unrestricted application_jet_local_spec_sep API.
                contract = (rf"\bapplication_jet_bitmachine_spec\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+\(Ty\.Prod\s+Word32\s+Word32\)\s+"
                            r"ResultTy\s+elements_null_data_environment_rep\s+"
                            r"elements_output_null_datum_literal_spec\s*\.$")
            elif name == "simplicity_transaction_id":
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Ty\.Unit\s+Word256\b")
            elif name == "simplicity_tx_is_final":
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Ty\.Unit\s+Bit\b")
            elif name in {"simplicity_tx_lock_height", "simplicity_tx_lock_time"}:
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Ty\.Unit\s+Word32\b")
            elif name in {"simplicity_check_lock_height", "simplicity_check_lock_time"}:
                contract = (rf"\bapplication_jet_partial_spec\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+\(Word\s+5\)\s+Ty\.Unit\b")
            elif name == "simplicity_input_pegin":
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Word32\s+"
                            r"\(Ty\.Sum\s+Ty\.Unit\s+\(Ty\.Sum\s+Ty\.Unit\s+Word256\)\)")
            elif name == "simplicity_current_pegin":
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Ty\.Unit\s+\(Ty\.Sum\s+Ty\.Unit\s+Word256\)")
            elif name in {"simplicity_tapleaf_version", "simplicity_script_cmr", "simplicity_genesis_block_hash"}:
                output = "Word8" if name == "simplicity_tapleaf_version" else "Word256"
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            rf"elements_ge\s+Elements\.env\s+Ty\.Unit\s+{output}\b")
            elif name == "simplicity_input_sequence":
                contract = (rf"\bapplication_jet_local_spec_sep\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Word32\s+"
                            r"\(Ty\.Sum\s+Ty\.Unit\s+Word32\)")
            else:
                contract = (rf"\bapplication_jet_local_spec\s+f_{re.escape(name)}\s+"
                            r"elements_ge\s+Elements\.env\s+Ty\.Unit\s+Word32\b"
                            if name in {"simplicity_version", "simplicity_lock_time", "simplicity_current_index", "simplicity_num_inputs", "simplicity_num_outputs", "simplicity_current_sequence"} else r"(?!)")
        body = statement[1].strip() if statement else ""
        conditional = body.startswith("memcpy_model")  # Generic families: memcpy only.
        arrows = top_level_connectives(body)
        # A direct contract must be the entire proposition. Searching anywhere
        # in a type accidentally accepts False -> contract and contract -> True.
        expected_arrows = 1 if family == "core" and conditional else 0
        if (not statement or not re.match(contract, body)
                or len(arrows) != expected_arrows):
            raise ValueError(f"coverage entry is not a direct canonical jet theorem: {module}.{theorem}")
        jets[name]["proof"] = f"{module}.{theorem}"
        jets[name]["condition"] = "memcpy_model" if conditional else ""
    for name, entry in DIVERGENCE_CONTRACTS.items():
        if name not in jets:
            raise ValueError(f"divergence entry for unknown jet: {name}")
        module, theorem = entry["module"], entry["theorem"]
        if (module, theorem) not in audited:
            raise ValueError(f"divergence theorem not publicly audited: {module}.{theorem}")
        code = checked_source_code((COQ / (module.replace(".", "/") + ".v")).read_text())
        statement = re.search(rf"\b(?:Theorem|Lemma|Corollary)\s+{re.escape(theorem)}\s*:(.*?)\bProof\.", code, re.S)
        compact = lambda text: re.sub(r"\s+", "", text)
        if not statement or compact(statement[1]) != compact(entry["contract"]):
            raise ValueError(f"divergence entry is not the exact whole-jet refutation: {module}.{theorem}")
        report = COQ / entry["report"]
        if not report.exists() or f"{module}.{theorem}" not in report.read_text():
            raise ValueError(f"divergence proof not documented in {entry['report']}: {name}")
        if jets[name]["proof"] and jets[name]["condition"] != "reported_mismatch":
            raise ValueError(f"conflicting unrestricted equivalence and divergence entries: {name}")
        jets[name]["divergence_proof"] = f"{module}.{theorem}"
    return list(jets.values())


def missing_equivalences(jets):
    """Neither a restricted contract nor a divergence proves equivalence."""
    return [row for row in jets
            if not row["proof"] or row["condition"] == "reported_mismatch"]


def missing_proofs(jets):
    """Proof coverage permits either equivalence or audited divergence."""
    return [row for row in missing_equivalences(jets)
            if not row.get("divergence_proof")]


def proof_roots(jets, names):
    """A scoped check must include negative evidence, not only positive entries."""
    rows = {row["function"]: row for row in jets}
    missing = [name for name in names if name not in rows or
               not (rows[name]["proof"] or rows[name].get("divergence_proof"))]
    if missing:
        raise ValueError("jets without registered proof entries: " + ", ".join(missing))
    return {proof.rsplit(".", 1)[0] for name in names
            for proof in (rows[name]["proof"], rows[name].get("divergence_proof", "")) if proof}


# Canonical credit is opt-in. A review binds an exact target, interpretation,
# execution theorem and reviewed snapshots. See C/JET_FIDELITY_REVIEW.md.
VERIFY = "simplicity_verify"
REVIEWED = {
    VERIFY: dict(
        program="CoreJets.Verify/Programs.Bit.verify",
        revision="e3b670103101108faa238df012676ff5d8b77cf9",
        target="C/jets.c:x86_64-linux-gnu:LP64:C/jets.v",
        port="C.jet_assertion_spec.verify_spec:Bit->Unit",
        domain="both-bits:jet_partial_local_spec:ge0:valid-frames",
        interpretation="verify_spec_option:option_Monad_Zero",
        cache="arbitrary-env:unused",
        dependencies="C.jet_verify_layout.assumptions",
        proof="C.jet_verify_layout.verify_local_spec",
    )
}
REVIEW_INPUTS = {
    "jet_source_target.tsv": "e08f743a9e10f532958120530ba7b419b90fec4daf69fed347ec8ccde61d5d3b",
    "jets.v": "093bf037b96c2a16f2eafb8401301a469e7c9f4c50ea9a8492f1c163d2a4cd88",
    "jet_assertion_spec.v": "20a8760a1f2fc287bd858344983042b64929da08c75ba40d92bd24c887b01a1e",
    "jet_partial.v": "119a26ea9d7a80733494dd1d93af17941b6edaa2fac20b36f80fdfb0da80176a",
    "jet_verify_layout.v": "6d2c2472fc6b392a0d3211f63d739c62c8729c21782ecd3281469456c2c8af19",
    "snapshots/C.jet_verify_layout.contracts": "98d711f8b4f7af3c68608afb10ce9229e769f96f08c5e8ac653680ce1da5af44",
    "snapshots/C.jet_verify_layout.assumptions": "d3e0bd8ece98ac4f616df46b02baf8ce34388922d86e0d429676c626855bbf0a",
}


def reviews():
    for path, expected in REVIEW_INPUTS.items():
        if hashlib.sha256((COQ / "C" / path).read_bytes()).hexdigest() != expected:
            raise ValueError(f"renew fidelity review for {path}")
    fields = tuple(REVIEWED[VERIFY])
    entries = {}
    for name, *values in records(COQ / "C/jet_fidelity.tsv", len(fields) + 1):
        if name in entries:
            raise ValueError(f"duplicate fidelity review for {name}")
        entries[name] = dict(zip(fields, values))
    return entries


def fidelity(jets, entries):
    if entries.keys() != REVIEWED.keys() or entries.keys() - {j["function"] for j in jets}:
        raise ValueError("missing or unreviewed canonical claim")
    result = []
    for row in jets:
        name, proof, condition = row["function"], row["proof"], row["condition"]
        details = dict.fromkeys(REVIEWED[VERIFY], "unreviewed")
        details.pop("proof")
        if proof:
            details["dependencies"] = proof.rsplit(".", 1)[0] + ".assumptions"
        if row["family"] == "bitcoin":
            details["domain"] = "Bitcoin representation and amount/count bounds require per-jet review"
            details["cache"] = ("raw projection required; caller construction outside scope"
                                if ".jet_bitcoin_raw_jets." in proof else
                                "no blanket correspondence for environment caches")
        if name in entries:
            record = entries[name]
            if condition or row["divergence_proof"] or record["proof"] != proof:
                raise ValueError(f"{name}: final theorem or premises changed")
            for key, value in REVIEWED[name].items():
                if record.get(key) != value:
                    raise ValueError(f"{name}: unreviewed {key}")
            details.update(record)
            state = "canonical-in-scope"
        elif not proof:
            state = "divergence" if row["divergence_proof"] else "missing"
        elif condition == "reported_mismatch":
            state = "restricted"
        elif condition:
            state = "conditional"
        elif row["family"] == "bitcoin":
            state = "restricted"
        else:
            state = "model"
        result.append({**row, **details, "fidelity": state})
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", action="store_true", help="list every jet, including all missing proofs")
    parser.add_argument("--require-complete", action="store_true",
                        help="fail if any declared jet lacks a final equivalence or divergence proof")
    parser.add_argument("--require-canonical", action="store_true",
                        help="also require reviewed canonical correspondence for every declaration")
    args = parser.parse_args()
    try:
        jets = inventory()
        property_conditions(jets)
        jets = fidelity(jets, reviews())
        states = Counter(row["fidelity"] for row in jets)
        public = records(COQ / "C/jet_public_theorems.txt", 2)
        finals = {row[key] for row in jets for key in ("proof", "divergence_proof") if row[key]}
    except (ValueError, OSError) as error:
        sys.exit(str(error))
    if args.csv:
        writer = csv.DictWriter(sys.stdout, fieldnames=list(jets[0]))
        writer.writeheader()
        for row in jets:
            writer.writerow({**row, "registrations": ";".join(row["registrations"])})
    else:
        for family in HEADERS:
            rows = [row for row in jets if row["family"] == family]
            direct = sum(bool(row["proof"]) and not row["condition"] for row in rows)
            conditional = sum(bool(condition_models(row["condition"])) for row in rows)
            reported = sum(row["condition"] == "reported_mismatch" for row in rows)
            divergent = sum(bool(row["divergence_proof"]) for row in rows)
            hashed = sum(bool(condition_properties(row["condition"])) for row in rows)
            print(f"{family}: {direct} proof entries without an extra library premise; "
                  f"{conditional} conditional; {hashed} on an open SHA-256 property; {divergent} divergence; "
                  f"{reported} restricted equivalence; {len(rows)} declared")
        missing = len(missing_proofs(jets))
        missing_equivalence = len(missing_equivalences(jets))
        divergent = sum(bool(row["divergence_proof"]) for row in jets)
        conditional = sum(bool(condition_models(row["condition"])) for row in jets)
        hash_conditional = [row for row in jets if condition_properties(row["condition"])
                            and not condition_models(row["condition"])]
        by_property = {prop: sum(prop in condition_properties(row["condition"]) for row in jets)
                       for prop in OPEN_HASH_PROPERTIES}
        by_model = {model: sum(model in condition_models(row["condition"]) for row in jets) for model in LIBRARY_MODELS}
        reported = [row for row in jets if row["condition"] == "reported_mismatch"]
        unregistered = sum(not row["registrations"] for row in jets)
        print(f"Registered modules: {len({m for m, _ in public})}; public theorems: {len(public)}; "
              f"outside final entries: {len({'.'.join(p) for p in public} - finals)}.")
        print("Fidelity: " + ", ".join(f"{n} {s}" for s, n in sorted(states.items())))
        print("Canonical scope: valid frames, ge0, both bits, unused environment for Verify. "
              "Dependencies: C/snapshots/C.jet_verify_layout.assumptions. "
              "Bitcoin: domain bounds and cache construction are not certified globally. See --csv.")
        print(f"Canonical objective: {states['canonical-in-scope']}/{len(jets)} "
              + ("complete" if states["canonical-in-scope"] == len(jets) else "incomplete"))
        print(f"Proof inventory: {len(jets) - missing}/{len(jets)}; remaining: {missing}; unregistered declarations: {unregistered}")
        print(f"Equivalence entries: {len(jets) - missing_equivalence}; divergence proofs: {divergent}.")
        print(f"Of the equivalence entries: {len(jets) - missing_equivalence - conditional - len(hash_conditional)} without an extra premise, "
              f"{conditional} conditional on an explicit library model ("
              + ", ".join(f"{n} {m}" for m, n in by_model.items())
              + "; model-use counts overlap for multi-model jets; library/compiler implementations not proved), "
              f"{len(hash_conditional)} conditional only on an open SHA-256 property.")
        print("Conditional on an open SHA-256 property (neither proved nor refuted; predicate mismatch reported, not corrected): "
              + ", ".join(f"{n} {p}" for p, n in by_property.items()) + ".")
        print(f"Separately: {len(reported)} proved only outside a reported specification mismatch; "
              "restricted equivalence alone does not count toward proof completion.")
        for row in jets:
            if row["divergence_proof"]:
                print(f"PROVED divergence (not corrected): {row['function']}: {row['divergence_proof']}")
        for row in reported:
            entry = REPORTED_MISMATCH_CONTRACTS[row["function"]]
            print(f"REPORTED mismatch (not corrected): {row['function']}: {entry['summary']}; "
                  f"literal contract {row['proof']} excludes exactly that set ({entry['report']})")
        for name, entry in property_conditions(jets):
            print(f"CONDITIONAL on {entry['property']} (mismatch reported, not corrected): {name}: "
                  f"{entry['summary']}; exact reduction {entry['module']}.{entry['theorem']} ({entry['report']})")
        print("Scope: public jet declarations in all three C headers. Proof validity requires check-jets.sh.")
    if args.require_canonical and states["canonical-in-scope"] != len(jets):
        sys.exit("Every-jet canonical correspondence is incomplete.")
    if args.require_complete and missing_proofs(jets):
        sys.exit("Every-jet proof coverage is incomplete: declared C jets lack final equivalence or divergence proofs.")


if __name__ == "__main__":
    main()
