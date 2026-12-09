"""Standalone pytest verification suite for:
"Fermionic Spin-Bundle Obstructions on the Absolute Twistor Line and
p-Perfected Tropical Descent of Frobenius Eigenspaces".

Verifies:
  1. Pillar 1: F_{1^2}[T, J]/(J^2=eps), Def 4.1 involution alpha^*, Prop 7.3
     global rigidity, Prop 7.5 exact Z[i] & float64 sigma-commutation (odd n<=99)
     and semigroup law (odd m,n<=51), plus explicit even-n failure.
  2. Pillar 2: Polar/Equatorial Lefschetz splitting across all 45 odd primes <= 199,
     H^0 + H^2 Fubini-Study degree quadrature, iterated polar Artin-Mazur counts,
     and Euler product convergence to L(2, chi_{-4}) = G, L(3, chi_{-4}) = pi^3/32,
     and Dedekind zeta_{Q(i)}(2).
  3. Pillar 3: Bosonic vs Fermionic spin-j bundles O(k) (k = 0..4), exact real-lift
     sigma-commutation, Z_2 spin-double-cover cocycle, complex mod-4 & mod-8
     coboundary impossibility, free-monoid N_{odd}^x arithmetic coboundary, and
     Weyl pole-swap traces (including O(1) trace == 1 + chi_{-4}(p)).
  4. Pillar 4: Tropicalization tau(f)(s) = -v_s(f) scaling shift, convexity,
     finite-polynomial & integer-slope obstruction on unperfected O_S,
     p-perfected Fontaine period t = log([eps]) exact Fraction/float64 automorphy,
     C_p descent for r in {1, 2, 3}, compact-annulus truncation exactness, Green's
     function cusp balance, and Tate curve E_p modular S-invariance.
  5. Live Lean 4.36.0 certification of all 18 theorems in
     `ConnesConsaniTwistorTropical.lean`:
       - `lean -DwarningAsError=true` (0 warnings, 0 sorryAx, 0 ofReduceBool)
       - `leanchecker --fresh ConnesConsaniTwistorTropical`
       - Strict axiom-set and source hygiene checks.
"""

from __future__ import annotations

import math
import os
import re
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path

import verify_paper as vp


HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "ConnesConsaniTwistorTropical.lean"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def test_pillar1_f12_algebra_prop73_rigidity_and_prop75_dynamics() -> None:
    res = vp.run_pillar1_f12_twistor_algebra_and_frobenius()
    assert res["f12_eps_sq_eq_one"] is True
    assert res["odd_n_fix_eps"] is True
    assert res["even_n_break_eps"] is True
    assert res["alpha_involution_ok"] is True
    assert res["alpha_homomorphism_ok"] is True
    assert res["chart_gluing_ok"] is True
    assert res["lydakis_day_protects_eps"] is True
    assert res["prop7_3_fixed_by_cube_count"] == 3
    assert res["prop7_3_rigidity_exact_f12"] is True
    assert res["prop7_3_base_fixed_all_odd"] is True
    assert res["exact_gaussian_sigma_checks"] == 50 * 8
    assert res["exact_gaussian_semigroup_checks"] == 26 * 26 * 4
    assert res["spinor_minus_sign_on_3_3_exact"] is True
    assert res["max_sigma_commutation_err_f64"] < 1e-15
    assert res["max_semigroup_err_f64"] < 1e-12
    assert res["even_n_breaks_sigma_all"] is True
    assert res["even_n_min_antipodal_chordal_gap"] > 0.999999


def test_pillar2_polar_equatorial_splitting_lefschetz_and_zeta() -> None:
    res = vp.run_pillar2_polar_equatorial_lefschetz_and_zeta()
    assert res["odd_primes_enumerated"] == 45
    assert res["max_prime_enumerated"] == 199
    assert res["all_polar_equatorial_identities_exact"] is True
    assert res["all_fixed_points_simple_index_plus_1"] is True
    assert res["max_fixed_point_chordal_residual"] < 1e-12
    assert res["max_fubini_study_degree_err"] < 1e-12
    assert abs(res["catalan_exact"] - 0.9159655941772190) < 1e-15
    assert abs(res["L3_exact_pi3_over_32"] - (math.pi**3) / 32.0) < 1e-15

    conv = res["euler_product_convergence"]
    assert len(conv) == 4
    assert conv[-1]["L2_abs_err"] < 1e-8
    assert conv[-1]["L3_abs_err"] < 1e-13
    assert conv[-1]["zeta_Qi_2_abs_err"] < 5e-6
    assert conv[-1]["L2_abs_err"] < conv[0]["L2_abs_err"]
    assert conv[-1]["L3_abs_err"] < conv[0]["L3_abs_err"]


def test_pillar3_boson_fermion_spin_bundles_and_cocycle_obstruction() -> None:
    res = vp.run_pillar3_boson_fermion_spin_bundles()
    bundles = {b["k"]: b for b in res["bundles"]}
    assert set(bundles.keys()) == {0, 1, 2, 3, 4}

    for k, b in bundles.items():
        assert b["dim_H0"] == k + 1
        assert b["real_lift_commutes_with_sigma"] is True
        assert b["real_lift_cocycle_exact"] is True
        assert b["complex_i_lift_keeps_cocycle"] is True
        assert b["arith_coboundary_strict_semigroup"] is True
        if k % 2 == 0:
            assert b["statistics"] == "boson"
            assert b["sigma_star_sq_sign"] == 1
            assert b["real_lift_minus_flip_pairs"] == 0
            assert b["complex_i_lift_sigma_sign_on_3mod4"] == 1
            assert b["weyl_trace_n_3mod4"] == (-1) ** (k // 2)
        else:
            assert b["statistics"] == "fermion"
            assert b["sigma_star_sq_sign"] == -1
            assert b["real_lift_minus_flip_pairs"] == 9
            assert b["complex_i_lift_sigma_sign_on_3mod4"] == -1
            assert b["weyl_trace_n_3mod4"] == 0

    assert res["mod4_coboundary_solutions_complex"] == 0
    assert res["mod8_coboundary_solutions_complex"] == 0
    assert res["arithmetic_free_monoid_coboundary_ok"] is True
    assert res["arithmetic_coboundary_breaks_mod4_locality"]["eta_5"] == 1
    assert res["arithmetic_coboundary_breaks_mod4_locality"]["eta_9"] == -1
    assert bundles[1]["weyl_trace_n_1mod4"] == 2
    assert bundles[1]["weyl_trace_n_3mod4"] == 0


def test_pillar4_tropical_scaling_site_descent_and_obstruction() -> None:
    res = vp.run_pillar4_tropical_scaling_site_descent()
    assert res["laurent_exact_scaling_shift_ok"] is True
    assert res["laurent_exact_scalar_shift_ok"] is True
    assert res["laurent_convex_ok"] is True
    assert res["laurent_integer_slopes_ok"] is True
    assert res["integer_slope_obstruction_checks"] == 400
    assert res["max_automorphy_err_all"] < 1e-14
    assert res["max_cp_descent_err_all"] < 1e-13
    assert res["max_compact_trunc_err_all"] == 0.0
    assert res["max_greens_balance_err_all"] < 1e-5

    for u_q in (Fraction(1, 13), Fraction(7, 10), Fraction(19, 3), Fraction(121, 5)):
        val_u, _ = vp.tau_fontaine_period_exact_frac(u_q, 11)
        val_pu, _ = vp.tau_fontaine_period_exact_frac(u_q * 11, 11)
        assert val_pu == val_u - 1

    for row in res["per_prime_period_reports"]:
        assert row["frac_automorphy_exact"] is True
        assert row["tate_curve_j_s_dual_rel_err"] < 1e-13
        assert abs(row["greens_cusp_jump_d_dlog"] - 1.0) < 1e-5


def test_lean4_certificate_and_fresh_leanchecker_replay() -> None:
    """Live certification of all 18 theorems in `ConnesConsaniTwistorTropical.lean`."""
    assert LEAN_FILE.exists(), f"Missing Lean certificate: {LEAN_FILE}"
    src = LEAN_FILE.read_text(encoding="utf-8")
    assert "import Mathlib" not in src
    assert "native_decide" not in src
    assert "@[extern" not in src
    assert re.search(r"^\s*axiom\s+", src, flags=re.M) is None
    assert re.search(r"\bsorry\b", src) is None

    with tempfile.TemporaryDirectory(prefix="lean_cc_twistor_") as tmpdir:
        olean_path = Path(tmpdir) / "ConnesConsaniTwistorTropical.olean"
        proc = subprocess.run(
            ["lean", "-DwarningAsError=true", "-o", str(olean_path), str(LEAN_FILE)],
            capture_output=True,
            text=True,
            timeout=180,
            check=False,
        )
        assert proc.returncode == 0, f"Lean compilation failed:\n{proc.stdout}\n{proc.stderr}"
        assert "sorryAx" not in proc.stdout
        assert "Lean.ofReduceBool" not in proc.stdout

        axiom_blocks = re.findall(
            r"depends on axioms:\s*\[([^\]]*)\]", proc.stdout, flags=re.S
        )
        assert len(axiom_blocks) == 18, proc.stdout
        for block in axiom_blocks:
            used = {tok.strip() for tok in block.split(",") if tok.strip()}
            assert used <= ALLOWED_AXIOMS, f"Unexpected axioms: {used}"

        env = os.environ.copy()
        env["LEAN_PATH"] = tmpdir
        chk = subprocess.run(
            ["leanchecker", "--fresh", "ConnesConsaniTwistorTropical"],
            env=env,
            capture_output=True,
            text=True,
            timeout=180,
            check=False,
        )
        assert chk.returncode == 0, f"leanchecker failed:\n{chk.stdout}\n{chk.stderr}"
