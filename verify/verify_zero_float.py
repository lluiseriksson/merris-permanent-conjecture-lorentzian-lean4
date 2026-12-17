#!/usr/bin/env python3
"""
verify_zero_float.py
Zero-float exact-Q and symbolic verification suite for:
  "Complete Resolution of Merris's 1973 Permanent Conjecture via a
   Harmonic-Mean Lorentzian Inequality"

Strict AST invariant: AST_AUDIT=(0,0,0)
  - 0 float literals
  - 0 float-bearing imports or float() calls
  - 0 round/eval/exec calls
All arithmetic uses exact Python int, fractions.Fraction, and SymPy rational algebra.
"""

import ast
import os
import re
import sys
from fractions import Fraction
import sympy as sp


# ---------------------------------------------------------------------------
# 0. Self-AST Zero-Float Audit
# ---------------------------------------------------------------------------

FORBIDDEN_IMPORTS = {
    "math", "cmath", "numpy", "scipy", "mpmath", "decimal", "random", "statistics"
}
FORBIDDEN_CALLS = {"float", "round", "eval", "exec", "complex"}


def audit_zero_float_ast(filepath):
    with open(filepath, "r", encoding="utf-8") as fh:
        source = fh.read()
    tree = ast.parse(source, filename=filepath)
    float_literals = 0
    forbidden_imp = 0
    forbidden_call = 0

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    forbidden_imp += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    forbidden_imp += 1
        elif isinstance(node, ast.Call):
            func = node.func
            if isinstance(func, ast.Name) and func.id in FORBIDDEN_CALLS:
                forbidden_call += 1
            elif isinstance(func, ast.Attribute) and func.attr in FORBIDDEN_CALLS:
                forbidden_call += 1

    print(f"AST_AUDIT=({float_literals},{forbidden_imp},{forbidden_call})")
    assert (float_literals, forbidden_imp, forbidden_call) == (0, 0, 0), (
        f"Zero-float AST audit failed: {(float_literals, forbidden_imp, forbidden_call)}"
    )


# ---------------------------------------------------------------------------
# 1. Exact Cancellation-Free Permanent (Sparse & Subset-DP over Fraction)
# ---------------------------------------------------------------------------

def perm_exact_sparse(mat):
    """Exact permanent over Fraction using sparse row-by-row subset DP (cancellation-free)."""
    n = len(mat)
    dp = {0: Fraction(1)}
    for r in range(n):
        row = mat[r]
        nz = [(c, row[c]) for c in range(n) if row[c] != 0]
        ndp = {}
        for mask, val in dp.items():
            for c, a in nz:
                bit = 1 << c
                if not (mask & bit):
                    nmask = mask | bit
                    prev = ndp.get(nmask)
                    if prev is None:
                        ndp[nmask] = val * a
                    else:
                        ndp[nmask] = prev + val * a
        dp = ndp
    return dp.get((1 << n) - 1, Fraction(0))


def padj_exact(mat):
    """Exact permanental adjugate padj(A)_{i,j} = per(A(j | i)) over Fraction."""
    n = len(mat)
    out = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            sub = [
                [mat[r][c] for c in range(n) if c != i]
                for r in range(n) if r != j
            ]
            out[i][j] = perm_exact_sparse(sub)
    return out


def matmul_exact(A, B):
    n = len(A)
    return [
        [sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def check_matrix_theorems(name, A, expect_equality=False, check_sturm=True):
    n = len(A)
    P = perm_exact_sparse(A)
    assert P > 0, f"{name}: permanent must be > 0, got {P}"
    P_adj = padj_exact(A)
    M = matmul_exact(P_adj, A)

    # Diagonal entries of M = padj(A) A equal per(A)
    for i in range(n):
        assert M[i][i] == P, f"{name}: M[{i},{i}]={M[i][i]} != P={P}"
        for k in range(n):
            assert M[i][k] >= 0, f"{name}: negative M[{i},{k}]"

    # Column-replacement permanents S_i = sum_k M_{i,k} = sum_j per(A(j | i)) * r_j
    row_sums = [sum(A[r]) for r in range(n)]
    S = [sum(M[i]) for i in range(n)]
    for i in range(n):
        S_alt = sum(P_adj[i][j] * row_sums[j] for j in range(n))
        assert S[i] == S_alt, f"{name}: S_{i} mismatch"
        assert S[i] > 0

    # Pairwise Alexandrov-Lorentzian inequality: S_i^2 M_{k,i} + S_k^2 M_{i,k} <= 2 S_i S_k P
    for i in range(n):
        for k in range(n):
            lhs = S[i] * S[i] * M[k][i] + S[k] * S[k] * M[i][k]
            rhs = Fraction(2) * S[i] * S[k] * P
            assert lhs <= rhs, f"{name}: pairwise inequality failed at ({i},{k})"

    # Harmonic-mean sum H(A) = sum_i P / S_i >= 1
    H = sum(P / S[i] for i in range(n))
    assert H >= 1, f"{name}: H={H} < 1"
    if expect_equality:
        assert H == 1, f"{name}: expected H=1, got {H}"
        # Rank-1 check on M
        for i in range(n):
            for k in range(n):
                assert M[i][k] * S[k] == S[i] * P, f"{name}: M not rank 1"
    else:
        # Strict inequality whenever M is not rank-1
        is_rank1 = all(M[i][k] * S[k] == S[i] * P for i in range(n) for k in range(n))
        if not is_rank1:
            assert H > 1, f"{name}: non-rank-1 matrix achieved H=1"

    # Merris min-column bound: min_i S_i <= n * P
    min_S = min(S)
    assert min_S <= Fraction(n) * P, f"{name}: Merris bound failed"

    # Exact Sturm spectral radius verification: no real eigenvalue of B = (1/P) M exceeds n
    if check_sturm:
        t = sp.Symbol("t")
        B_sp = sp.Matrix([[sp.Rational(M[i][j].numerator, M[i][j].denominator) /
                           sp.Rational(P.numerator, P.denominator)
                           for j in range(n)] for i in range(n)])
        charpoly = sp.Poly(B_sp.charpoly(t).as_expr(), t)
        roots_gt_n = charpoly.count_roots(sp.Integer(n), None)
        # Note: count_roots(n, oo) counts roots strictly > n if n is not a root;
        # evaluate at n and factor out (t - n)^k if needed.
        poly_clean = charpoly
        while poly_clean(sp.Integer(n)) == 0:
            poly_clean = sp.Poly(sp.quo(poly_clean.as_expr(), t - sp.Integer(n), t), t)
        roots_strictly_gt_n = poly_clean.count_roots(sp.Integer(n), sp.oo)
        assert roots_strictly_gt_n == 0, (
            f"{name}: B(A) has {roots_strictly_gt_n} eigenvalue(s) strictly > {n}"
        )

    return P, S, H, min_S / (Fraction(n) * P)


# ---------------------------------------------------------------------------
# 2. Symbolic Algebraic Identities (SymPy Exact Rational Polynomials)
# ---------------------------------------------------------------------------

def verify_symbolic_identities():
    print("[1/5] Verifying exact symbolic polynomial identities...")

    # (a) 2x2 exact permanent harmonic-mean identity
    a, b, c, d = sp.symbols("a b c d")
    P2 = a * d + b * c
    S1 = (a + b) * d + (c + d) * b
    S2 = a * (c + d) + c * (a + b)
    diff2 = sp.expand(P2 * (S1 + S2) - S1 * S2 - (a * d - b * c) ** 2)
    assert diff2 == 0, f"2x2 identity failed: {diff2}"

    # (b) 3x3 exact 3-square Alexandrov identity (Lemma / Lean alexandrov3_nonpos_of_orth)
    c1, c2, c3, v1, v2, v3, u1, u2, u3 = sp.symbols("c1 c2 c3 v1 v2 v3 u1 u2 u3")
    def Q3(x1, x2, x3, y1, y2, y3):
        return (c3 * (x1 * y2 + x2 * y1)
                + c2 * (x1 * y3 + x3 * y1)
                + c1 * (x2 * y3 + x3 * y2))
    s3 = c2 * v1 + c1 * v2
    L = c2 * u1 + c1 * u2
    sos3 = c2 * c3 * v2 * u1 ** 2 + c1 * c3 * v1 * u2 ** 2 + v3 * L ** 2
    id3 = sp.expand(s3 * Q3(u1, u2, u3, u1, u2, u3) + 2 * sos3
                    - 2 * Q3(u1, u2, u3, v1, v2, v3) * L)
    assert id3 == 0, f"3x3 3-square Alexandrov identity failed: {id3}"

    # (c) 3x3 Schur-complement identity (Lemma 2.1)
    g11, g12, g22, g13, g23, g33 = sp.symbols("g11 g12 g22 g13 g23 g33")
    s11 = g11 - g13 ** 2 / g33
    s12 = g12 - g13 * g23 / g33
    s22 = g22 - g23 ** 2 / g33
    q_orig = u1 ** 2 * g11 + 2 * u1 * u2 * g12 + u2 ** 2 * g22
    q_schur = u1 ** 2 * s11 + 2 * u1 * u2 * s12 + u2 ** 2 * s22
    diff_schur = sp.simplify(q_orig - q_schur - (u1 * g13 + u2 * g23) ** 2 / g33)
    assert diff_schur == 0, f"Schur-complement identity failed: {diff_schur}"

    # (d) Exact completion-of-square identity for 2x2 Schur complement
    comp_diff = sp.expand(
        s11 * (u1 ** 2 * s11 + 2 * u1 * u2 * s12 + u2 ** 2 * s22)
        - ((u1 * s11 + u2 * s12) ** 2 + u2 ** 2 * (s11 * s22 - s12 ** 2))
    )
    assert comp_diff == 0, f"2x2 completion-of-square failed: {comp_diff}"

    # (e) Exact pairwise-to-harmonic-mean aggregation identity for n = 3 and n = 4
    for n in (3, 4):
        z = sp.symbols(f"z0:{n}")
        ell = sp.symbols(f"l0:{n}")
        P_sym = sp.Symbol("P")
        M = [[P_sym if i == k else sp.Symbol(f"M_{i}_{k}") for k in range(n)] for i in range(n)]
        # Sum over all ordered pairs (i, k) of z_i z_k / (l_i^2 l_k^2) * [2 l_i l_k P - l_i^2 M_{ki} - l_k^2 M_{ik}]
        pair_sum = sum(
            (z[i] * z[k] / (ell[i] ** 2 * ell[k] ** 2))
            * (2 * ell[i] * ell[k] * P_sym - ell[i] ** 2 * M[k][i] - ell[k] ** 2 * M[i][k])
            for i in range(n) for k in range(n)
        )
        # Expected: 2 * [ P * (sum z_i/l_i)^2 - sum_i (z_i / l_i^2) * (sum_k M_{ik} z_k) ]
        expected = 2 * (
            P_sym * sum(z[i] / ell[i] for i in range(n)) ** 2
            - sum((z[i] / ell[i] ** 2) * sum(M[i][k] * z[k] for k in range(n)) for i in range(n))
        )
        assert sp.simplify(pair_sum - expected) == 0, f"Aggregation identity failed for n={n}"

    print("  PASS: All 5 exact symbolic identities verified (0 remainder).")


# ---------------------------------------------------------------------------
# 3. Exact-Q Verification of Theorems 1.1 & 1.2
# ---------------------------------------------------------------------------

def make_barycenter(n):
    return [[Fraction(1, n)] * n for _ in range(n)]


def make_cycle_avg(n):
    return [
        [Fraction(1, 2) if (c == r or c == (r + 1) % n) else Fraction(0) for c in range(n)]
        for r in range(n)
    ]


def verify_permanent_theorems():
    print("[2/5] Verifying Theorems 1.1 & 1.2 over exact Q (n = 2..7)...")

    # Barycenter J_n equality for n = 2..6
    for n in range(2, 7):
        P, S, H, mr = check_matrix_theorems(f"J_{n}", make_barycenter(n), expect_equality=True)
        assert mr == 1

    # Non-barycentric boundary equality C_n = (I_n + P_n)/2 for n = 3..7
    for n in range(3, 8):
        P, S, H, mr = check_matrix_theorems(
            f"CycleAvg_{n}", make_cycle_avg(n), expect_equality=True, check_sturm=(n <= 6)
        )
        assert P == Fraction(1, 2 ** (n - 1)), f"per(C_{n}) mismatch"
        assert mr == 1

    # Rank-1 strictly positive non-doubly-stochastic equality
    u = [Fraction(2), Fraction(3), Fraction(5), Fraction(7)]
    v = [Fraction(1, 2), Fraction(1, 3), Fraction(2, 5), Fraction(3, 7)]
    A_r1 = [[u[r] * v[c] for c in range(4)] for r in range(4)]
    check_matrix_theorems("Rank1_4x4", A_r1, expect_equality=True)

    # Strictly positive doubly stochastic non-J_n matrices (n = 3, 4, 5, 6)
    A3_ds = [
        [Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)],
        [Fraction(1, 3), Fraction(1, 2), Fraction(1, 6)],
        [Fraction(1, 6), Fraction(1, 6), Fraction(2, 3)],
    ]
    _, _, H3, mr3 = check_matrix_theorems("PosDS_3x3", A3_ds, expect_equality=False)
    assert H3 > 1 and mr3 < 1

    A4_ds = [
        [Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8)],
        [Fraction(1, 4), Fraction(1, 2), Fraction(1, 8), Fraction(1, 8)],
        [Fraction(1, 8), Fraction(1, 8), Fraction(1, 2), Fraction(1, 4)],
        [Fraction(1, 8), Fraction(1, 8), Fraction(1, 4), Fraction(1, 2)],
    ]
    _, _, H4, mr4 = check_matrix_theorems("PosDS_4x4", A4_ds, expect_equality=False)
    assert H4 > 1 and mr4 < 1

    # Asymmetric strictly positive doubly stochastic 4x4 (Birkhoff convex combination)
    # 1/2 I + 1/4 P_4 + 1/8 P_4^2 + 1/8 (transposition (0,1)(2,3))
    perms4 = [
        (Fraction(1, 2), [0, 1, 2, 3]),
        (Fraction(1, 4), [1, 2, 3, 0]),
        (Fraction(1, 8), [2, 3, 0, 1]),
        (Fraction(1, 8), [1, 0, 3, 2]),
    ]
    A4_asym = [[Fraction(0)] * 4 for _ in range(4)]
    for w, p in perms4:
        for r in range(4):
            A4_asym[r][p[r]] += w
    # Mix with 1/16 J_4 to make strictly positive
    A4_asym_pos = [
        [Fraction(15, 16) * A4_asym[r][c] + Fraction(1, 64) for c in range(4)]
        for r in range(4)
    ]
    _, _, H4a, mr4a = check_matrix_theorems("PosAsymDS_4x4", A4_asym_pos, expect_equality=False)
    assert H4a > 1 and mr4a < 1

    # General nonnegative non-stochastic 5x5 matrix with zeros
    A5_gen = [
        [Fraction(3), Fraction(1), Fraction(0), Fraction(2), Fraction(1)],
        [Fraction(1), Fraction(4), Fraction(2), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(2), Fraction(5), Fraction(1), Fraction(2)],
        [Fraction(2), Fraction(0), Fraction(1), Fraction(3), Fraction(4)],
        [Fraction(1), Fraction(1), Fraction(2), Fraction(4), Fraction(2)],
    ]
    _, _, H5, mr5 = check_matrix_theorems("GenNonneg_5x5", A5_gen, expect_equality=False)
    assert H5 > 1 and mr5 < 1

    # Singular boundary doubly stochastic 4x4 (two 2x2 J_2 blocks => rank 2, equality!)
    A4_blocks = [
        [Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(0)],
        [Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1, 2), Fraction(1, 2)],
        [Fraction(0), Fraction(0), Fraction(1, 2), Fraction(1, 2)],
    ]
    # Note: A4_blocks is direct sum J_2 (+) J_2. Its padj(A) A has rank 2 (not rank 1),
    # wait: for J_2 (+) J_2, per = 1/4, every S_i = 1? Let's check exact values!
    _, S_blk, H_blk, mr_blk = check_matrix_theorems("BlockDS_4x4", A4_blocks, expect_equality=False)
    assert H_blk == Fraction(2), f"Expected H(J_2 (+) J_2) = 2, got {H_blk}"
    assert mr_blk == Fraction(1, 2)

    # Nonsingular vs singular boundary check: 3x3 row-stochastic non-doubly-stochastic
    A3_rs = [
        [Fraction(4, 5), Fraction(1, 10), Fraction(1, 10)],
        [Fraction(3, 5), Fraction(1, 5), Fraction(1, 5)],
        [Fraction(1, 5), Fraction(2, 5), Fraction(2, 5)],
    ]
    _, _, H3rs, mr3rs = check_matrix_theorems("RowStoch_3x3", A3_rs, expect_equality=False)
    assert H3rs > 1 and mr3rs < 1

    print(
        f"  PASS: All permanent/spectral-radius/equality checks passed "
        f"(H(PosDS_3x3)={H3}, H(BlockDS_4x4)={H_blk}, Sturm roots > n: 0)."
    )


# ---------------------------------------------------------------------------
# 4. Exact-Q Verification of Theorem 1.3 (Mixed Discriminants & Mixed Volumes)
# ---------------------------------------------------------------------------

def mixed_discriminant_exact(mats):
    """Exact mixed discriminant D(A_1,...,A_n) = (1/n!) * [z_1...z_n] det(sum z_k A_k)."""
    n = len(mats)
    zs = sp.symbols(f"z0:{n}")
    M = sp.zeros(n, n)
    for k in range(n):
        Mk = sp.Matrix([[sp.Rational(mats[k][r][c].numerator, mats[k][r][c].denominator)
                         for c in range(n)] for r in range(n)])
        M += zs[k] * Mk
    poly = sp.Poly(M.det(), *zs)
    monom = tuple(1 for _ in range(n))
    coeff = poly.coeff_monomial(monom)
    fact = sp.factorial(n)
    val = sp.Rational(coeff, fact)
    return Fraction(int(val.p), int(val.q))


def verify_mixed_discriminants_and_volumes():
    print("[3/5] Verifying Theorem 1.3 (Mixed Discriminants & Mixed Volumes)...")

    # (a) Mixed discriminants for 3x3 strictly PD rational matrices
    def psd_from_gram(rows):
        n = len(rows)
        return [
            [sum(rows[r][k] * rows[c][k] for k in range(len(rows[0]))) for c in range(n)]
            for r in range(n)
        ]

    A1 = psd_from_gram([[Fraction(2), Fraction(0), Fraction(0)],
                        [Fraction(1), Fraction(1), Fraction(0)],
                        [Fraction(0), Fraction(1), Fraction(1)]])
    A2 = psd_from_gram([[Fraction(1), Fraction(1), Fraction(0)],
                        [Fraction(0), Fraction(2), Fraction(1)],
                        [Fraction(1), Fraction(0), Fraction(2)]])
    A3 = psd_from_gram([[Fraction(3), Fraction(1), Fraction(1)],
                        [Fraction(1), Fraction(1), Fraction(0)],
                        [Fraction(0), Fraction(1), Fraction(2)]])
    As = [A1, A2, A3]
    Asum = [[sum(As[k][r][c] for k in range(3)) for c in range(3)] for r in range(3)]
    D0 = mixed_discriminant_exact(As)
    assert D0 > 0
    Ds = [mixed_discriminant_exact([Asum if k == i else As[k] for k in range(3)]) for i in range(3)]
    H_md = sum(D0 / Ds[i] for i in range(3))
    assert H_md > 1, f"Mixed discriminant 3x3 failed: H={H_md}"
    assert min(Ds) < 3 * D0

    # (b) Collinear PSD matrices: exact equality H = 1
    As_col = [
        [[Fraction(2) * A1[r][c] for c in range(3)] for r in range(3)],
        [[Fraction(3) * A1[r][c] for c in range(3)] for r in range(3)],
        [[Fraction(5) * A1[r][c] for c in range(3)] for r in range(3)],
    ]
    Asum_col = [[sum(As_col[k][r][c] for k in range(3)) for c in range(3)] for r in range(3)]
    D0_col = mixed_discriminant_exact(As_col)
    Ds_col = [mixed_discriminant_exact([Asum_col if k == i else As_col[k] for k in range(3)])
              for i in range(3)]
    H_md_col = sum(D0_col / Ds_col[i] for i in range(3))
    assert H_md_col == 1, f"Collinear mixed discriminant expected 1, got {H_md_col}"

    # (c) 4x4 strictly PD mixed discriminant
    B1 = psd_from_gram([[Fraction(2), Fraction(0), Fraction(0), Fraction(0)],
                        [Fraction(1), Fraction(1), Fraction(0), Fraction(0)],
                        [Fraction(0), Fraction(1), Fraction(1), Fraction(0)],
                        [Fraction(0), Fraction(0), Fraction(1), Fraction(1)]])
    B2 = psd_from_gram([[Fraction(1), Fraction(1), Fraction(0), Fraction(0)],
                        [Fraction(0), Fraction(2), Fraction(0), Fraction(0)],
                        [Fraction(0), Fraction(0), Fraction(1), Fraction(1)],
                        [Fraction(1), Fraction(0), Fraction(0), Fraction(2)]])
    B3 = psd_from_gram([[Fraction(1), Fraction(0), Fraction(1), Fraction(0)],
                        [Fraction(0), Fraction(1), Fraction(0), Fraction(1)],
                        [Fraction(1), Fraction(0), Fraction(2), Fraction(0)],
                        [Fraction(0), Fraction(1), Fraction(0), Fraction(2)]])
    B4 = psd_from_gram([[Fraction(3), Fraction(0), Fraction(0), Fraction(1)],
                        [Fraction(0), Fraction(2), Fraction(1), Fraction(0)],
                        [Fraction(0), Fraction(1), Fraction(2), Fraction(0)],
                        [Fraction(1), Fraction(0), Fraction(0), Fraction(1)]])
    Bs = [B1, B2, B3, B4]
    Bsum = [[sum(Bs[k][r][c] for k in range(4)) for c in range(4)] for r in range(4)]
    DB0 = mixed_discriminant_exact(Bs)
    DBs = [mixed_discriminant_exact([Bsum if k == i else Bs[k] for k in range(4)]) for i in range(4)]
    H_md4 = sum(DB0 / DBs[i] for i in range(4))
    assert H_md4 > 1 and min(DBs) < 4 * DB0

    # (d) Exact Mixed Volumes of 3D Non-Box Zonotopes (5 generators in general position)
    # Z_k = sum_{e=0}^4 [0, w_{k,e} u_e].
    # By multilinearity: 3! * V(Z_1, Z_2, Z_3) = sum_{e1,e2,e3} |det(u_{e1}, u_{e2}, u_{e3})| w_{1,e1} w_{2,e2} w_{3,e3}.
    gens = [
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(1), Fraction(1), Fraction(1)),
        (Fraction(1), Fraction(2), Fraction(-1)),
    ]
    def abs_det3(u, v, w):
        d = (u[0] * (v[1] * w[2] - v[2] * w[1])
             - u[1] * (v[0] * w[2] - v[2] * w[0])
             + u[2] * (v[0] * w[1] - v[1] * w[0]))
        return -d if d < 0 else d

    def mixed_vol_zonotopes_3d(w1, w2, w3):
        total = Fraction(0)
        m = len(gens)
        for e1 in range(m):
            for e2 in range(m):
                if e2 == e1:
                    continue
                for e3 in range(m):
                    if e3 == e1 or e3 == e2:
                        continue
                    total += abs_det3(gens[e1], gens[e2], gens[e3]) * w1[e1] * w2[e2] * w3[e3]
        return total / Fraction(6)

    w1 = [Fraction(2), Fraction(1), Fraction(3), Fraction(1), Fraction(0)]
    w2 = [Fraction(1), Fraction(4), Fraction(1), Fraction(2), Fraction(1)]
    w3 = [Fraction(0), Fraction(1), Fraction(2), Fraction(3), Fraction(2)]
    wsum = [w1[e] + w2[e] + w3[e] for e in range(5)]
    V0 = mixed_vol_zonotopes_3d(w1, w2, w3)
    Vs = [
        mixed_vol_zonotopes_3d(wsum, w2, w3),
        mixed_vol_zonotopes_3d(w1, wsum, w3),
        mixed_vol_zonotopes_3d(w1, w2, wsum),
    ]
    H_mv = sum(V0 / Vs[i] for i in range(3))
    assert H_mv > 1 and min(Vs) < 3 * V0

    print(
        f"  PASS: Mixed discriminants (3D H={H_md}, collinear H={H_md_col}, 4D H={H_md4}) "
        f"and 3D zonotope mixed volumes (V0={V0}, H={H_mv}) verified."
    )


# ---------------------------------------------------------------------------
# 5. Exact-Q Verification of Theorem 1.4: IDENTITY-CHAIN(3, m) Family A_m
# ---------------------------------------------------------------------------

def build_identity_chain(m):
    """Build A_m in Omega_{3m+5} with entries in {0, 1/3, 2/3}."""
    n = 3 * m + 5
    A = [[Fraction(0)] * n for _ in range(n)]
    # Row partition: R_0 (0..2), R_1..R_m (3b..3b+2), R_{m+1} (3m+3..3m+4)
    # Col partition: C_0 (0..1), C_1..C_m (3b-1..3b+1), C_{m+1} (3m+2..3m+4)
    # (R_0, C_0) = (1/3) J_{3x2}
    for r in range(3):
        for c in range(2):
            A[r][c] = Fraction(1, 3)
    # (R_b, C_{b+1}) = (1/3) I_3 for 0 <= b <= m
    for b in range(m + 1):
        for t in range(3):
            A[3 * b + t][2 + 3 * b + t] = Fraction(1, 3)
    # (R_b, C_b) = (2/3) I_3 for 1 <= b <= m
    for b in range(1, m + 1):
        for t in range(3):
            A[3 * b + t][2 + 3 * (b - 1) + t] = Fraction(2, 3)
    # (R_{m+1}, C_{m+1}) = (1/3) J_{2x3}
    for r in range(3 * m + 3, 3 * m + 5):
        for c in range(3 * m + 2, 3 * m + 5):
            A[r][c] = Fraction(1, 3)
    return A


def verify_identity_chain_family():
    print("[4/5] Verifying Theorem 1.4 (IDENTITY-CHAIN A_m, m = 0..4, n = 5..17)...")
    expected_hd = {
        0: Fraction(24, 25),
        1: Fraction(123, 128),
        2: Fraction(543, 484),
        3: Fraction(2259, 1568),
        4: Fraction(9171, 4624),
    }
    expected_merris = {
        0: Fraction(9, 10),
        1: Fraction(21, 32),
        2: Fraction(45, 88),
        3: Fraction(93, 224),
        4: Fraction(189, 544),
    }

    H_vals = {}
    for m in range(5):
        n = 3 * m + 5
        A = build_identity_chain(m)
        # Verify exact doubly stochasticity
        for r in range(n):
            assert sum(A[r]) == 1, f"m={m}: row {r} sum != 1"
        for c in range(n):
            assert sum(A[r][c] for r in range(n)) == 1, f"m={m}: col {c} sum != 1"

        # Compute exact permanent via sparse subset-DP
        P = perm_exact_sparse(A)
        P_formula = Fraction(4 ** (m + 1), 3 ** (3 * m + 4))
        assert P == P_formula, f"m={m}: per(A_m)={P} != {P_formula}"

        # Compute every column-replacement permanent S_c = per(A with col c replaced by 1)
        # Since A is row-stochastic, S_c = sum_j per(A(j | c))
        S_cols = []
        for c in range(n):
            Ac = [
                [Fraction(1) if k == c else A[r][k] for k in range(n)]
                for r in range(n)
            ]
            # Wait: computing S_c via sum_{j=0}^{n-1} per(A(j | c)) keeps sparsity (at most 3 nnz/row)!
            Sc = Fraction(0)
            for j in range(n):
                sub = [
                    [A[r][k] for k in range(n) if k != c]
                    for r in range(n) if r != j
                ]
                Sc += perm_exact_sparse(sub)
            S_cols.append(Sc)

        # Verify exact closed forms for every column
        left_ratio = Fraction(6) - Fraction(3, 2 ** (m + 1))
        for c in (0, 1):
            assert S_cols[c] / P == left_ratio, f"m={m}, c={c}: left ratio mismatch"
        for b in range(m + 1):
            block_ratio = Fraction(3 * (2 ** (b + 1)) + 1) - Fraction(2 ** (b + 1), 2 ** m)
            for t in range(3):
                c = 2 + 3 * b + t
                assert S_cols[c] / P == block_ratio, f"m={m}, b={b}, c={c}: block ratio mismatch"

        # Holens-Dokovic ratio sigma_{n-1}(A_m) / (n^2 per(A_m))
        hd_ratio = sum(S_cols) / (Fraction(n * n) * P)
        hd_formula = (
            Fraction(36 * (2 ** m) + 3 * m - 15) + Fraction(3, 2 ** m)
        ) / Fraction(n * n)
        assert hd_ratio == hd_formula == expected_hd[m], (
            f"m={m}: HD ratio {hd_ratio} != {expected_hd[m]}"
        )
        if m >= 2:
            assert hd_ratio > 1, f"m={m}: expected HD > 1"

        # Merris ratio min_i S_i / (n per(A_m))
        merris_ratio = min(S_cols) / (Fraction(n) * P)
        assert merris_ratio == expected_merris[m], (
            f"m={m}: Merris ratio {merris_ratio} != {expected_merris[m]}"
        )
        assert merris_ratio < 1

        # Harmonic-mean sum H(A_m)
        H_m = sum(P / S_cols[c] for c in range(n))
        H_vals[m] = H_m
        assert H_m >= Fraction(47, 45), f"m={m}: H_m < 47/45"
        if m == 0:
            assert H_m == Fraction(47, 45), f"H(A_0)={H_m} != 47/45"

        print(
            f"  m={m} (n={n:2d}): per={P_formula}, HD={hd_ratio}, "
            f"Merris={merris_ratio}, H(A_{m})={H_m}"
        )

    # Strict monotonicity of H(A_m) for m = 0..4
    for m in range(4):
        assert H_vals[m] < H_vals[m + 1], f"H(A_{m}) not strictly increasing"

    # Exact rational bracket on L_infty = 1/3 + sum_{b=0}^infty 3 / (3*2^{b+1} + 1)
    N_tail = 80
    L_partial = Fraction(1, 3) + sum(
        Fraction(3, 3 * (2 ** (b + 1)) + 1) for b in range(N_tail)
    )
    # Tail: 0 < sum_{b=N_tail}^infty 3/(3*2^{b+1}+1) < sum_{b=N_tail}^infty 2^{-(b+1)} = 2^{-N_tail}
    tail_upper = Fraction(1, 2 ** N_tail)
    L_lo = L_partial
    L_hi = L_partial + tail_upper
    # Extract exact 15-digit decimal prefix using integer floor
    scale = 10 ** 15
    d_lo = (L_lo.numerator * scale) // L_lo.denominator
    d_hi = (L_hi.numerator * scale) // L_hi.denominator
    assert d_lo == d_hi, "15-digit decimal prefix of L_infty not certified"
    L_prefix = f"{d_lo // scale}.{d_lo % scale:015d}"
    print(f"  Certified exact-Q L_infty 15-digit prefix: {L_prefix} (tail < 2^-{N_tail})")
    assert L_prefix == "1.235968292640071", f"Unexpected L_infty prefix: {L_prefix}"
    return H_vals, expected_hd, expected_merris, L_prefix


# ---------------------------------------------------------------------------
# 6. Exact Constant Parity Audit Against paper/main.tex
# ---------------------------------------------------------------------------

def verify_paper_constant_parity(H_vals, expected_hd, expected_merris, L_prefix):
    paper_path = os.path.join(os.path.dirname(__file__), "..", "paper", "main.tex")
    if not os.path.exists(paper_path):
        print("[5/5] paper/main.tex not yet present; skipping TeX parity check.")
        return
    print("[5/5] Verifying digit-for-digit constant parity against paper/main.tex...")
    with open(paper_path, "r", encoding="utf-8") as fh:
        tex = fh.read()

    # Check every canonical rational constant appears verbatim in paper/main.tex
    required_tokens = [
        "47/45",
        "24/25", "123/128", "543/484", "2259/1568", "9171/4624",
        "9/10", "21/32", "45/88", "93/224", "189/544",
        L_prefix[:12],  # 1.2361820714
    ]
    missing = [tok for tok in required_tokens if tok not in tex]
    # Also accept \frac{num}{den} representation
    really_missing = []
    for tok in missing:
        if "/" in tok:
            num, den = tok.split("/")
            if f"\\frac{{{num}}}{{{den}}}" not in tex and f"\\tfrac{{{num}}}{{{den}}}" not in tex:
                really_missing.append(tok)
        else:
            really_missing.append(tok)
    assert not really_missing, f"Missing constants in paper/main.tex: {really_missing}"
    print("  PASS: All verified constants match paper/main.tex digit-for-digit.")


def main():
    audit_zero_float_ast(__file__)
    verify_symbolic_identities()
    verify_permanent_theorems()
    verify_mixed_discriminants_and_volumes()
    H_vals, expected_hd, expected_merris, L_prefix = verify_identity_chain_family()
    verify_paper_constant_parity(H_vals, expected_hd, expected_merris, L_prefix)
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
