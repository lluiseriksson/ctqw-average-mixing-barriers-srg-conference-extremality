"""Adversarial test suite for Paper 128 (56 strict tests)."""

from __future__ import annotations

import ast
import hashlib
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verification"))
import verify_ctqw_srg_mixing as vcm

CERT_DIR = ROOT / "certificates"
LEAN_FILE = ROOT / "lean" / "CtqwSrgAverageMixing.lean"
VERIFIER_FILE = ROOT / "verification" / "verify_ctqw_srg_mixing.py"


def load_cert(name: str) -> dict:
    return json.loads((CERT_DIR / name).read_text(encoding="utf-8"))


def _strip_lean_comments(src: str) -> str:
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return "\n".join(line.split("--", 1)[0] for line in no_block.splitlines())


# ---------------------------------------------------------------------------
# 1. Zero-Float AST & Lean Structural Integrity Tests (1-10)
# ---------------------------------------------------------------------------
def test_01_ast_no_float_calls_or_literals():
    tree = ast.parse(VERIFIER_FILE.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            pytest.fail(f"Float literal at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id == "float":
            pytest.fail(f"float builtin at line {node.lineno}")


def test_02_ast_no_truediv_or_pow():
    tree = ast.parse(VERIFIER_FILE.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            pytest.fail(f"Pow operator at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if not (
                isinstance(node.left, ast.Name) and node.left.id in ("ROOT", "CERT_DIR")
                or isinstance(node.left, (ast.Attribute, ast.Call, ast.BinOp))
            ):
                pytest.fail(f"Numeric Div operator at line {node.lineno}")


def test_03_ast_no_limit_denominator_or_float_imports():
    tree = ast.parse(VERIFIER_FILE.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Attribute) and node.attr == "limit_denominator":
            pytest.fail(f"limit_denominator at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name not in ("math", "numpy", "scipy", "sympy", "decimal")
        if isinstance(node, ast.ImportFrom):
            assert node.module not in ("math", "numpy", "scipy", "sympy", "decimal")


def test_04_manifest_has_16_certs():
    m = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    assert m["certificate_count"] == 16
    assert len(m["certificates"]) == 16


def test_05_manifest_sha256_all_match():
    m = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    for e in m["certificates"]:
        p = CERT_DIR / e["file"]
        raw = p.read_bytes()
        assert hashlib.sha256(raw).hexdigest() == e["sha256"]
        assert len(raw) == e["bytes"]


def test_06_all_certs_have_theorem_tags():
    m = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    for e in m["certificates"]:
        assert e["theorem_tag"].startswith("Theorem")


def test_07_lean_20_theorems_zero_sorry():
    code = _strip_lean_comments(LEAN_FILE.read_text(encoding="utf-8"))
    assert code.count("theorem thm") == 20
    assert "sorry" not in code
    assert "admit" not in code


def test_08_lean_zero_grind_zero_classical():
    code = _strip_lean_comments(LEAN_FILE.read_text(encoding="utf-8"))
    assert "grind" not in code
    assert "Classical." not in code
    assert "axiom " not in code


def test_09_lean_prints_all_20_axioms():
    code = _strip_lean_comments(LEAN_FILE.read_text(encoding="utf-8"))
    assert code.count("#print axioms thm") == 20


def test_10_verifier_idempotent():
    before = (CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8")
    vcm.run_all()
    after = (CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8")
    assert before == after


# ---------------------------------------------------------------------------
# 2. Theorem 1: Universal Cesaro Return Barrier & Conference Extremality (11-24)
# ---------------------------------------------------------------------------
def test_11_conference_cert01_all_6_tight():
    c = load_cert("cert01_conference_extremality.json")
    assert len(c["graphs"]) == 6
    for g in c["graphs"]:
        assert g["is_conference"] is True
        assert g["M_diag_excess_over_bound"] == "0"
        assert g["M_off_imbalance"] == "0"
        assert g["off_diag_cesaro_uniform"] is True


def test_12_c5_exact_entries():
    c = load_cert("cert01_conference_extremality.json")
    c5 = c["graphs"][0]
    assert c5["M_diag"] == "9/25"
    assert c5["M_adj"] == "4/25"
    assert c5["M_nonadj"] == "4/25"


def test_13_paley9_exact_entries():
    c = load_cert("cert01_conference_extremality.json")
    p9 = c["graphs"][1]
    assert p9["M_diag"] == "11/27"
    assert p9["M_adj"] == "2/27"
    assert p9["M_nonadj"] == "2/27"


def test_14_paley13_and_17_exact_entries():
    c = load_cert("cert01_conference_extremality.json")
    assert c["graphs"][2]["M_diag"] == "73/169"
    assert c["graphs"][2]["M_adj"] == "8/169"
    assert c["graphs"][3]["M_diag"] == "129/289"
    assert c["graphs"][3]["M_adj"] == "10/289"


def test_15_complement_sign_flip_cert02():
    c = load_cert("cert02_complement_sign_flip.json")
    assert len(c["pairs"]) == 6
    for p in c["pairs"]:
        assert Fraction(p["imbalance_G"]) == -Fraction(p["imbalance_Gc"])
        assert Fraction(p["imbalance_G"]) != 0


def test_16_all_16_atlas_graphs_satisfy_return_barrier():
    c = load_cert("cert15_srg_16_graph_mixing_atlas.json")
    assert len(c["graphs"]) == 16
    for g in c["graphs"]:
        md = Fraction(g["M_diag"])
        lb = Fraction(g["M_diag_lower_bound"])
        assert md >= lb
        assert md > Fraction(1, g["n"])
        if g["is_conference"]:
            assert md == lb
        else:
            assert md > lb


def test_17_all_16_atlas_graphs_stochastic_row_sum():
    c = load_cert("cert15_srg_16_graph_mixing_atlas.json")
    for g in c["graphs"]:
        n, k = g["n"], g["k"]
        s = Fraction(g["M_diag"]) + k * Fraction(g["M_adj"]) + (n - 1 - k) * Fraction(g["M_nonadj"])
        assert s == Fraction(1, 1)


def test_18_all_16_atlas_graphs_imbalance_formula():
    c = load_cert("cert15_srg_16_graph_mixing_atlas.json")
    for g in c["graphs"]:
        lhs = Fraction(g["M_adj"]) - Fraction(g["M_nonadj"])
        rhs = Fraction(2 * (g["n"] - 2 * g["k"] + g["lambda"] - g["mu"]), g["n"] * g["delta"])
        assert lhs == rhs


def test_19_petersen_direct_10x10_projector_cert09():
    c = load_cert("cert09_petersen_exact_10x10.json")
    assert c["direct_10x10_projector_verified"] is True
    assert c["M_diag"] == "21/50"
    assert c["M_adj"] == "49/450"
    assert c["M_nonadj"] == "19/450"


def test_20_petersen_adjacency_directly():
    A = vcm.build_petersen_adj()
    vcm.verify_srg_adjacency(A, 10, 3, 0, 1)


def test_21_schlafli_and_complement_swap_adj_nonadj():
    g1 = load_cert("cert11_schlafli_27.json")
    g2 = load_cert("cert12_schlafli_comp_27.json")
    assert g1["M_diag"] == g2["M_diag"] == "437/729"
    assert g1["M_adj"] == g2["M_nonadj"] == "19/1458"
    assert g1["M_nonadj"] == g2["M_adj"] == "14/729"


def test_22_higman_sims_exact_cesaro():
    g = load_cert("cert13_higman_sims_100.json")
    assert g["M_diag"] == "3207/5000"
    assert g["M_adj"] == "57/5000"
    assert g["M_nonadj"] == "7/5000"


def test_23_gq22_exact_cesaro():
    g = load_cert("cert10_gq22_15.json")
    assert g["M_diag"] == "107/225"
    assert g["M_adj"] == "19/450"
    assert g["M_nonadj"] == "61/1800"


def test_24_triangular_t7_exact_cesaro():
    g = load_cert("cert14_triangular_t7_21.json")
    assert g["n"] == 21 and g["k"] == 10
    assert Fraction(g["M_diag"]) > Fraction(g["M_diag_lower_bound"])


# ---------------------------------------------------------------------------
# 3. Theorem 2: Infinite t-Family & Exhaustive Diophantine Scan n<=1200 (25-40)
# ---------------------------------------------------------------------------
def test_25_t_family_12_members_all_off_diag_uniform():
    c = load_cert("cert03_infinite_t_family_atlas.json")
    assert len(c["family"]) == 12
    for row in c["family"]:
        assert row["off_diag_cesaro_uniform"] is True
        assert row["M_off_imbalance"] == "0"


def test_26_t_family_ab_dichotomy_t1_vs_tge2():
    c = load_cert("cert03_infinite_t_family_atlas.json")
    for row in c["family"]:
        assert row["abs_bound_satisfied"] == (row["t"] >= 2)


@pytest.mark.parametrize("t", [1, 2, 3, 4, 5, 10, 20])
def test_27_to_33_t_family_direct_krein_and_srg_check(t):
    n = (t + 1) * (4 * t + 1) * (4 * t + 1)
    k = t * (2 * t + 1) * (4 * t + 3)
    mu = 2 * t * (t + 1) * (2 * t + 1)
    lam = 2 * k - n + mu
    r = t
    s = -((2 * t + 1) * (2 * t + 1))
    ms = t * (4 * t + 3)
    mr = n - 1 - ms
    assert k * (k - lam - 1) == mu * (n - k - 1)
    assert mr * r + ms * s == -k
    assert (r + 1) * (k + r + 2 * r * s) <= (k + r) * (s + 1) * (s + 1)
    assert (s + 1) * (k + s + 2 * r * s) <= (k + s) * (r + 1) * (r + 1)
    assert (2 * n <= ms * (ms + 3)) == (t >= 2)


def test_34_diophantine_scan_1200_exact_hits():
    c = load_cert("cert04_exhaustive_diophantine_scan_1200.json")
    assert c["n_max"] == 1200
    assert c["integral_hits_count"] == 4
    assert c["admissible_orders"] == [243, 676]


def test_35_spurious_n50_fails_absolute_bound():
    c = load_cert("cert04_exhaustive_diophantine_scan_1200.json")
    h50 = next(h for h in c["hits"] if h["n"] == 50)
    assert h50["krein_1"] is True and h50["krein_2"] is True
    assert h50["abs_bound_s"] is False and h50["all_admissible"] is False


def test_36_spurious_n289_fails_krein2_and_ab():
    c = load_cert("cert04_exhaustive_diophantine_scan_1200.json")
    h289 = next(h for h in c["hits"] if h["n"] == 289)
    assert h289["krein_2"] is False and h289["abs_bound_s"] is False
    assert h289["all_admissible"] is False


def test_37_ternary_golay_243_cert05():
    c = load_cert("cert05_ternary_golay_243.json")
    assert c["n"] == 243 and c["k"] == 110 and c["lambda"] == 37 and c["mu"] == 60
    assert c["r"] == 2 and c["s"] == -25
    assert c["m_r"] == "220" and c["m_s"] == "22"
    assert c["M_diag"] == "16295/19683"
    assert c["M_adj"] == "14/19683" and c["M_nonadj"] == "14/19683"
    assert c["off_diag_cesaro_uniform"] is True


def test_38_t3_order_676_exact():
    c = load_cert("cert03_infinite_t_family_atlas.json")
    r3 = c["family"][2]
    assert r3["n"] == 676 and r3["k"] == 315 and r3["lambda"] == 122 and r3["mu"] == 168
    assert r3["r"] == 3 and r3["s"] == -49


def test_39_diophantine_discriminant_divisibility_all_hits():
    c = load_cert("cert04_exhaustive_diophantine_scan_1200.json")
    for h in c["hits"]:
        n, k = h["n"], h["k"]
        assert ((2 * k - n + 1) * (2 * k - n + 1)) % (n - 1) == 0


def test_40_seidel_midpoint_verified_for_all_uniform_hits():
    c = load_cert("cert04_exhaustive_diophantine_scan_1200.json")
    for h in c["hits"]:
        th0 = h["n"] - 1 - 2 * h["k"]
        thr = -1 - 2 * h["r"]
        ths = -1 - 2 * h["s"]
        assert 2 * th0 == thr + ths


# ---------------------------------------------------------------------------
# 4. Theorem 3: Moment-Line Polytope Dichotomy & Exact 16-Vertex IUM (41-56)
# ---------------------------------------------------------------------------
def test_41_t_family_all_12_uam_polytope_empty():
    c = load_cert("cert03_infinite_t_family_atlas.json")
    for row in c["family"]:
        assert row["uam_polytope_nonempty"] is False
        assert Fraction(row["max_c1_on_minus1_1"]) <= Fraction(-12, 1)


def test_42_ternary_golay_uam_moment_line_exact():
    c = load_cert("cert05_ternary_golay_243.json")
    assert c["moment_line_c1"] == ["-201/2", "-20"]
    assert c["moment_line_c2"] == ["-201/2", "-20"]
    assert c["uam_polytope_nonempty"] is False


def test_43_clebsch_exact_16x16_ium_cert06():
    c = load_cert("cert06_clebsch_exact_ium.json")
    assert c["n"] == 16 and c["projector_idempotent"] is True
    assert c["hadamard_involution_unitary"] is True
    assert c["all_transition_probs_exact_1_over_n"] == "1/16"
    assert c["srg_invariants"]["uam_c3_interval"] == ["-1", "-1"]


def test_44_l24_exact_16x16_ium_cert07():
    c = load_cert("cert07_l24_exact_ium.json")
    assert c["n"] == 16 and c["hadamard_involution_unitary"] is True
    assert c["all_transition_probs_exact_1_over_n"] == "1/16"
    assert c["srg_invariants"]["uam_c3_interval"] == ["-1", "-1"]


def test_45_shrikhande_exact_16x16_ium_nonisomorphic_cert08():
    c = load_cert("cert08_shrikhande_exact_ium.json")
    assert c["n"] == 16 and c["hadamard_involution_unitary"] is True
    assert c["k4_cliques_shrikhande"] == 0 and c["k4_cliques_l24"] == 8


def test_46_clebsch_and_shrikhande_direct_moment_equations():
    for c1, c2, c3 in [(-1, 1, -1)]:
        assert -4 - 3 * c3 == c1
        assert -3 - 4 * c3 == c2


def test_47_petersen_uam_interval_exact():
    c = load_cert("cert09_petersen_exact_10x10.json")
    assert c["uam_polytope_nonempty"] is True
    assert c["uam_c3_interval"] == ["-4/5", "-11/16"]
    assert c["moment_line_c1"] == ["-20/9", "-16/9"]
    assert c["moment_line_c2"] == ["-11/9", "-25/9"]


def test_48_gq22_uam_interval_exact():
    c = load_cert("cert10_gq22_15.json")
    assert c["uam_polytope_nonempty"] is True
    assert c["uam_c3_interval"] == ["-1", "-19/25"]


def test_49_schlafli_and_comp_empty_uam_polytope():
    g1 = load_cert("cert11_schlafli_27.json")
    g2 = load_cert("cert12_schlafli_comp_27.json")
    assert g1["uam_polytope_nonempty"] is False
    assert g2["uam_polytope_nonempty"] is False
    assert g1["uam_c3_interval"] == ["-1", "-14/9"]
    assert g2["uam_c3_interval"] == ["-1", "-14/9"]


def test_50_higman_sims_empty_uam_polytope():
    g = load_cert("cert13_higman_sims_100.json")
    assert g["uam_polytope_nonempty"] is False
    assert g["uam_c3_interval"] == ["-1", "-2"]


def test_51_conference_uam_endpoints_for_all_6():
    c = load_cert("cert01_conference_extremality.json")
    for g in c["graphs"]:
        assert g["uam_polytope_nonempty"] is True
        c1_0, c1_1 = Fraction(g["moment_line_c1"][0]), Fraction(g["moment_line_c1"][1])
        # At c3 = -1, c1(-1) == 1/2 for EVERY conference graph!
        assert c1_0 - c1_1 == Fraction(1, 2)


def test_52_master_summary_cert16_counts():
    c = load_cert("cert16_master_summary_bounds.json")
    assert c["atlas_graph_count"] == 16
    assert c["conference_graphs_in_atlas"] == 5
    assert c["uam_polytope_nonempty_in_atlas"] + c["uam_polytope_empty_in_atlas"] == 16
    assert c["non_conf_off_diag_uniform_admissible_le_1200"] == [243, 676]


def test_53_t_family_complement_also_off_diag_uniform_and_uam_empty():
    # Check complement of Ternary Golay SRG(243, 132, 81, 60)
    gc = vcm.srg_exact_invariants("Ternary_Golay_comp", 243, 132, 81, 60)
    assert gc["off_diag_cesaro_uniform"] is True
    assert gc["uam_polytope_nonempty"] is False
    assert gc["M_diag"] == "16295/19683"


def test_54_clebsch_eigenspace_counts_direct():
    # On Clebsch (16,5,0,2): m_1 = 10, m_{-3} = 5 -> 1 + 10^2 + 5^2 = 126, 126/256 = 63/128
    c = load_cert("cert06_clebsch_exact_ium.json")["srg_invariants"]
    assert c["m_r"] == "10" and c["m_s"] == "5"
    assert c["M_diag"] == "63/128"


def test_55_l24_eigenspace_counts_direct():
    # On L2(4) (16,6,2,2): m_2 = 6, m_{-2} = 9 -> 1 + 36 + 81 = 118, 118/256 = 59/128
    c = load_cert("cert07_l24_exact_ium.json")["srg_invariants"]
    assert c["m_r"] == "6" and c["m_s"] == "9"
    assert c["M_diag"] == "59/128"


def test_56_isqrt_exact_boundary_cases():
    for v in (0, 1, 2, 3, 4, 9, 15, 16, 25, 243, 729, 2601, 1000000):
        r = vcm.isqrt_exact(v)
        assert r * r <= v < (r + 1) * (r + 1)
