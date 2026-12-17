#!/usr/bin/env python3
"""
hp_check.py
50-digit mpmath high-precision verification suite for:
  "Complete Resolution of Merris's 1973 Permanent Conjecture via a
   Harmonic-Mean Lorentzian Inequality"

Prints HP_ALL_PASS on success.
"""

import mpmath as mp


def perm_mp(mat):
    """Cancellation-free subset-DP permanent in mpmath arithmetic."""
    n = len(mat)
    dp = {0: mp.mpf(1)}
    for r in range(n):
        row = mat[r]
        ndp = {}
        for mask, val in dp.items():
            for c in range(n):
                a = row[c]
                if a == 0:
                    continue
                bit = 1 << c
                if not (mask & bit):
                    nmask = mask | bit
                    ndp[nmask] = ndp.get(nmask, mp.mpf(0)) + val * a
        dp = ndp
    return dp.get((1 << n) - 1, mp.mpf(0))


def padj_mp(mat):
    n = len(mat)
    out = [[mp.mpf(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            sub = [[mat[r][c] for c in range(n) if c != i] for r in range(n) if r != j]
            out[i][j] = perm_mp(sub)
    return out


def sinkhorn_mp(A, iters=300):
    """Scale strictly positive matrix A to doubly stochastic matrix at 65-digit precision."""
    n = len(A)
    M = [[mp.mpf(A[r][c]) for c in range(n)] for r in range(n)]
    for _ in range(iters):
        for r in range(n):
            rs = mp.fsum(M[r])
            M[r] = [x / rs for x in M[r]]
        for c in range(n):
            cs = mp.fsum(M[r][c] for r in range(n))
            for r in range(n):
                M[r][c] /= cs
    return M


def check_perron_bound_mp(name, A):
    n = len(A)
    P = perm_mp(A)
    assert P > 0
    PA = padj_mp(A)
    B = [
        [mp.fsum(PA[i][k] * A[k][j] for k in range(n)) / P for j in range(n)]
        for i in range(n)
    ]
    S = [mp.fsum(B[i]) for i in range(n)]
    H = mp.fsum(mp.mpf(1) / S[i] for i in range(n))
    assert H > mp.mpf(1) + mp.mpf("1e-30"), f"{name}: H={H} not strictly > 1"
    assert min(S) < mp.mpf(n) - mp.mpf("1e-30"), f"{name}: min S_i not < n"

    # Power iteration for Perron eigenvector v > 0 of B
    v = [mp.mpf(1) for _ in range(n)]
    for _ in range(300):
        w = [mp.fsum(B[i][j] * v[j] for j in range(n)) for i in range(n)]
        norm = mp.fsum(w)
        v = [x / norm for x in w]
    Bv = [mp.fsum(B[i][j] * v[j] for j in range(n)) for i in range(n)]
    ratios = [Bv[i] / v[i] for i in range(n)]
    cw_lo = min(ratios)
    cw_hi = max(ratios)
    assert cw_hi - cw_lo < mp.mpf("1e-50"), f"{name}: Perron eigenvector did not converge"
    assert cw_hi < mp.mpf(n), f"{name}: spectral radius {cw_hi} >= {n}"
    print(f"  {name}: H={mp.nstr(H, 18)}, min(S/P)={mp.nstr(min(S), 18)}, rho(B)={mp.nstr(cw_hi, 18)} < {n}")


def mixed_discriminant_3d_mp(As):
    """Exact 3x3 mixed discriminant via polarization over 7 subsets:
    3! D(A1,A2,A3) = det(A1+A2+A3) - det(A1+A2) - det(A1+A3) - det(A2+A3) + det(A1) + det(A2) + det(A3)."""
    def det3(M):
        return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
                - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
    def addm(mats):
        return [[mp.fsum(X[r][c] for X in mats) for c in range(3)] for r in range(3)]
    A1, A2, A3 = As
    val = (det3(addm([A1, A2, A3]))
           - det3(addm([A1, A2])) - det3(addm([A1, A3])) - det3(addm([A2, A3]))
           + det3(A1) + det3(A2) + det3(A3))
    return val / mp.mpf(6)


def main():
    mp.mp.dps = 65

    # 1. Compute L_infty = 1/3 + sum_{b=0}^infty 3 / (3 * 2^{b+1} + 1) with certified tail bound
    N_terms = 250
    L_inf = mp.mpf(1) / 3 + mp.fsum(
        mp.mpf(3) / (3 * mp.power(2, b + 1) + 1) for b in range(N_terms)
    )
    tail_bound = mp.power(2, -N_terms)
    assert tail_bound < mp.mpf("1e-75")
    L_50 = mp.nstr(L_inf, 51)  # 1 integer digit + 50 fractional digits
    print(f"[1/4] L_infty (50+ digits) = {L_50} (tail < {mp.nstr(tail_bound, 5)})")
    assert L_50.startswith("1.235968292640071")

    # 2. Verify IDENTITY-CHAIN H(A_m) convergence and monotonicity up to m = 200
    def H_chain_mp(m):
        left = mp.mpf(2) / (mp.mpf(6) - mp.mpf(3) / mp.power(2, m + 1))
        blocks = mp.fsum(
            mp.mpf(3) / (3 * mp.power(2, b + 1) + 1 - mp.power(2, b + 1 - m))
            for b in range(m + 1)
        )
        return left + blocks

    prev = mp.mpf(0)
    for m in (0, 1, 2, 3, 4, 10, 50, 200):
        hm = H_chain_mp(m)
        assert hm > prev, f"H_chain not increasing at m={m}"
        assert hm < L_inf, f"H_chain({m}) >= L_inf"
        prev = hm
    assert abs(L_inf - H_chain_mp(200)) < mp.mpf("1e-55")
    print(f"[2/4] IDENTITY-CHAIN H(A_200) matches L_infty to < 1e-55; H(A_0)={mp.nstr(H_chain_mp(0), 20)}")

    # 3. Transcendental doubly stochastic matrices (4x4 and 5x5) via Sinkhorn scaling
    print("[3/4] Checking transcendental Sinkhorn doubly stochastic matrices (n=4,5)...")
    phi = (1 + mp.sqrt(5)) / 2
    A4_raw = [
        [mp.pi, mp.e, mp.sqrt(2), mp.log(2)],
        [mp.sqrt(3), phi, mp.pi / 2, mp.e / 3],
        [mp.log(3), mp.sqrt(5), mp.e, mp.pi / 4],
        [phi / 2, mp.log(5), mp.sqrt(7), mp.pi],
    ]
    A4_ds = sinkhorn_mp(A4_raw)
    for r in range(4):
        assert abs(mp.fsum(A4_ds[r]) - 1) < mp.mpf("1e-55")
    for c in range(4):
        assert abs(mp.fsum(A4_ds[r][c] for r in range(4)) - 1) < mp.mpf("1e-55")
    check_perron_bound_mp("Transcendental_DS_4x4", A4_ds)

    A5_raw = [
        [mp.pi, mp.e, mp.sqrt(2), mp.log(2), phi],
        [mp.sqrt(3), mp.pi * 2, mp.log(3), mp.e / 2, mp.sqrt(5)],
        [mp.log(5), mp.sqrt(7), mp.pi / 3, phi * 2, mp.e],
        [mp.e / 4, phi, mp.sqrt(11), mp.pi, mp.log(7)],
        [mp.sqrt(2), mp.log(2), mp.e, mp.sqrt(3), mp.pi * phi],
    ]
    A5_ds = sinkhorn_mp(A5_raw)
    for r in range(5):
        assert abs(mp.fsum(A5_ds[r]) - 1) < mp.mpf("1e-55")
    check_perron_bound_mp("Transcendental_DS_5x5", A5_ds)

    # 4. Transcendental strictly PD mixed discriminants (3x3)
    print("[4/4] Checking transcendental 3x3 PD mixed discriminants...")
    def gram(G):
        return [[mp.fsum(G[r][k] * G[c][k] for k in range(3)) for c in range(3)] for r in range(3)]
    M1 = gram([[mp.pi, mp.mpf(0), mp.mpf(0)], [mp.e, mp.sqrt(2), mp.mpf(0)], [phi, mp.log(2), mp.sqrt(3)]])
    M2 = gram([[mp.sqrt(5), mp.log(3), mp.mpf(0)], [mp.mpf(0), mp.pi, mp.e], [mp.mpf(1), mp.mpf(0), phi]])
    M3 = gram([[mp.e, mp.mpf(1), mp.sqrt(2)], [mp.log(5), mp.sqrt(7), mp.mpf(0)], [mp.mpf(0), phi, mp.pi]])
    Msum = [[M1[r][c] + M2[r][c] + M3[r][c] for c in range(3)] for r in range(3)]
    D0 = mixed_discriminant_3d_mp([M1, M2, M3])
    Ds = [
        mixed_discriminant_3d_mp([Msum, M2, M3]),
        mixed_discriminant_3d_mp([M1, Msum, M3]),
        mixed_discriminant_3d_mp([M1, M2, Msum]),
    ]
    H_md = mp.fsum(D0 / Ds[i] for i in range(3))
    assert H_md > mp.mpf(1) + mp.mpf("1e-20")
    assert min(Ds) < 3 * D0
    print(f"  Transcendental_MD_3x3: H={mp.nstr(H_md, 18)}, min(D_i/D)={mp.nstr(min(Ds)/D0, 18)} < 3")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
