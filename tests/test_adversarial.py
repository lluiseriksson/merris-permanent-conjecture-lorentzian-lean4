#!/usr/bin/env python3
"""
test_adversarial.py
Adversarial negative-control and end-to-end verification tests for:
  "Complete Resolution of Merris's 1973 Permanent Conjecture via a
   Harmonic-Mean Lorentzian Inequality"

Run with: pytest -v -W error
"""

import os
import subprocess
import sys
from fractions import Fraction

REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(REPO_ROOT, "verify"))

import verify_zero_float as vzf


def test_non_lorentzian_tournament_breaks_harmonic_and_merris():
    """
    Negative control 1:
    Pairwise determinant / log-concavity B_{ik} * B_{ki} <= 1 is STRICTLY INSUFFICIENT
    for the harmonic-mean inequality, Merris's min-column bound, or rho(B) <= n.
    Here B_{ii} = 1 and B_{ik} * B_{ki} = 1 for all pairs, yet H(B) = 6/7 < 1,
    min_i S_i = 7/2 > 3, and rho(B) = 7/2 > 3.
    """
    B = [
        [Fraction(1), Fraction(2), Fraction(1, 2)],
        [Fraction(1, 2), Fraction(1), Fraction(2)],
        [Fraction(2), Fraction(1, 2), Fraction(1)],
    ]
    n = 3
    for i in range(n):
        assert B[i][i] == 1
        for k in range(n):
            assert B[i][k] * B[k][i] == 1
    S = [sum(row) for row in B]
    assert S == [Fraction(7, 2)] * 3
    H = sum(Fraction(1) / s for s in S)
    assert H == Fraction(6, 7) < 1
    assert min(S) == Fraction(7, 2) > n
    # Pairwise signature-1 condition fails for (0, 1): S_0^2 B_{1,0} + S_1^2 B_{0,1} > 2 S_0 S_1
    lhs = S[0] ** 2 * B[1][0] + S[1] ** 2 * B[0][1]
    rhs = Fraction(2) * S[0] * S[1]
    assert lhs > rhs


def test_signed_affine_doubly_stochastic_breaks_merris():
    """
    Negative control 2:
    Dropping entrywise nonnegativity breaks Merris's conjecture even when row sums = 1,
    col sums = 1, per(A) > 0, and every S_i > 0.
    For circulant(-1/3, 2/3, 2/3): per(A) = 1/9, S_1 = S_2 = S_3 = 1 = 9 * per(A) > 3 * per(A).
    """
    A = [
        [Fraction(-1, 3), Fraction(2, 3), Fraction(2, 3)],
        [Fraction(2, 3), Fraction(-1, 3), Fraction(2, 3)],
        [Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)],
    ]
    for r in range(3):
        assert sum(A[r]) == 1
    for c in range(3):
        assert sum(A[r][c] for r in range(3)) == 1
    P = vzf.perm_exact_sparse(A)
    assert P == Fraction(1, 9)
    PA = vzf.padj_exact(A)
    S = [sum(PA[i]) for i in range(3)]
    assert S == [Fraction(1), Fraction(1), Fraction(1)]
    assert min(S) == Fraction(9) * P > Fraction(3) * P
    assert sum(P / s for s in S) == Fraction(1, 3) < 1


def test_max_version_of_merris_fails():
    """
    Negative control 3:
    Replacing min by max fails in Omega_n: n * per(A) < max_i S_i(A).
    Verified explicitly on A_1 in Omega_8 (max S_i = 11 * per > 8 * per,
    while min S_i = (21/4) * per < 8 * per) and A_2 in Omega_{11} (max S_i = 23 * per > 11 * per).
    """
    A_m1 = vzf.build_identity_chain(1)
    P8 = vzf.perm_exact_sparse(A_m1)
    S8 = [
        sum(
            vzf.perm_exact_sparse(
                [[A_m1[r][k] for k in range(8) if k != c] for r in range(8) if r != j]
            )
            for j in range(8)
        )
        for c in range(8)
    ]
    assert max(S8) == Fraction(11) * P8 > Fraction(8) * P8
    assert min(S8) == Fraction(21, 4) * P8 < Fraction(8) * P8
    assert sum(P8 / s for s in S8) == Fraction(533, 462) > 1

    A_m2 = vzf.build_identity_chain(2)
    P11 = vzf.perm_exact_sparse(A_m2)
    # Column 10 (in C_3, b = 2) has ratio 3 * 2^3 + 1 - 2^{3-2} = 23 > 11
    S10 = sum(
        vzf.perm_exact_sparse(
            [[A_m2[r][k] for k in range(11) if k != 10] for r in range(11) if r != j]
        )
        for j in range(11)
    )
    assert S10 == Fraction(23) * P11 > Fraction(11) * P11


def test_holens_dokovic_fails_while_harmonic_and_merris_hold():
    """
    Negative control 4:
    Holens-Dokovic arithmetic-mean conjecture sigma_{n-1}(A) <= n^2 per(A) fails
    for A_2 (543/484 > 1) and A_3 (2259/1568 > 1), while Merris and harmonic-mean hold strictly.
    """
    for m, expected_hd in ((2, Fraction(543, 484)), (3, Fraction(2259, 1568))):
        n = 3 * m + 5
        A = vzf.build_identity_chain(m)
        P = vzf.perm_exact_sparse(A)
        S = [
            sum(
                vzf.perm_exact_sparse(
                    [[A[r][k] for k in range(n) if k != c] for r in range(n) if r != j]
                )
                for j in range(n)
            )
            for c in range(n)
        ]
        hd = sum(S) / (Fraction(n * n) * P)
        assert hd == expected_hd > 1
        assert min(S) < n * P
        assert sum(P / s for s in S) > 1


def test_interior_perturbation_breaks_boundary_equality():
    """
    Positive-interior rigidity check:
    C_n = (I_n + P_n)/2 achieves exact equality H = 1 on the boundary of Omega_n,
    whereas (99/100) C_n + (1/100) J_n lies in the positive interior (and != J_n)
    and strictly satisfies H > 1 and min_i S_i < n * per.
    """
    for n in (3, 4, 5):
        C = vzf.make_cycle_avg(n)
        _, _, H_eq, mr_eq = vzf.check_matrix_theorems(
            f"Cycle_{n}", C, expect_equality=True, check_sturm=False
        )
        assert H_eq == 1 and mr_eq == 1
        J = vzf.make_barycenter(n)
        Pert = [
            [Fraction(99, 100) * C[r][c] + Fraction(1, 100) * J[r][c] for c in range(n)]
            for r in range(n)
        ]
        _, _, H_p, mr_p = vzf.check_matrix_theorems(
            f"PertCycle_{n}", Pert, expect_equality=False, check_sturm=False
        )
        assert H_p > 1 and mr_p < 1


def test_verify_zero_float_and_hp_scripts_pass():
    """End-to-end execution check of Layer 2 (zero-float) and Layer 3 (50-digit mpmath)."""
    r1 = subprocess.run(
        [sys.executable, os.path.join(REPO_ROOT, "verify", "verify_zero_float.py")],
        capture_output=True, text=True, check=True
    )
    assert "AST_AUDIT=(0,0,0)" in r1.stdout
    assert "ZERO_FLOAT_ALL_PASS" in r1.stdout

    r2 = subprocess.run(
        [sys.executable, os.path.join(REPO_ROOT, "verify", "hp_check.py")],
        capture_output=True, text=True, check=True
    )
    assert "HP_ALL_PASS" in r2.stdout
