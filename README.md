# Complete Resolution of Merris's 1973 Permanent Conjecture via a Harmonic-Mean Lorentzian Inequality

**Author:** Lluis Eriksson  
**License:** MIT

This repository contains the paper source (`paper/main.tex`, `paper/main.pdf`) and four-layer verification suite accompanying our unconditional all-dimension resolution of **Russell Merris's 1973 Permanent Conjecture** (*Amer. Math. Monthly* **80** (1973), 791-793; **Minc Conjecture 18**):

$$n \operatorname{per}(A) \ge \min_{1 \le i \le n} \sum_{j=1}^n \operatorname{per}(A(j \mid i)) \qquad \forall\, A \in \Omega_n,\; n \ge 1,$$

established via the sharper **Harmonic-Mean Lorentzian Inequality** $\sum_{i=1}^n \frac{z_i\,\partial_1\cdots\partial_n f}{(\partial^{[n]\setminus\{i\}} f)(z)} \ge 1$ together with its exact rank-1 equality rigidity, the universal spectral radius bound $\rho(\operatorname{padj}(A)\,A) \le n\operatorname{per}(A)$, mixed discriminant and mixed volume analogues, and the closed-form exponential separation family $A_m \in \Omega_{3m+5}$ separating the failing Holens-Djokovic arithmetic mean ($\Theta(2^{n/3}/n^2)$) from the valid harmonic-mean and Merris bounds.

## Verification Layers

| Layer | Files | Command | Guarantees |
|---|---|---|---|
| **1. Lean 4.36.0 (`Init`-only)** | `lean/MerrisLorentzian.lean`, `lean/AuditAxioms.lean` | `cd lean && lake build MerrisLorentzian AuditAxioms` | `-DwarningAsError=true`, zero Mathlib, 0 `sorry`/`admit`/`native_decide`, all 15 audited declarations use only standard axioms subset of `{propext, Quot.sound}` (no `Classical.choice`). |
| **2. Zero-float exact-$\mathbb{Q}$ & SymPy** | `verify/verify_zero_float.py` | `python verify/verify_zero_float.py` | Self-enforced `AST_AUDIT=(0,0,0)`, exact symbolic identities, exact `Fraction` + Sturm spectral-radius checks, exact mixed discriminants & 3D zonotope mixed volumes, exact sparse-DP checks on $A_m$ ($m=0..4$, $n=5..17$), digit-for-digit constant parity against `paper/main.tex`. |
| **3. 50-digit `mpmath`** | `verify/hp_check.py` | `python verify/hp_check.py` | Certifies $L_\infty = 1.23596829264007175864691197535816305421197538099363\dots$ (tail $< 5.6 \times 10^{-76}$), checks $H(A_m)$ monotonicity up to $m=200$, verifies transcendental Sinkhorn doubly stochastic matrices & PD mixed discriminants (`HP_ALL_PASS`). |
| **4. Adversarial `pytest`** | `tests/test_adversarial.py` | `pytest -v -W error tests/test_adversarial.py` | Verifies negative controls: non-Lorentzian tournament matrix ($B_{ik}B_{ki}=1$, $H=6/7<1$), signed circulant $(-1/3,2/3,2/3)$ ($H=1/3<1$), failure of $\max$ variant, Holens-Djokovic violation at $m=2,3$, interior perturbation breaking boundary equality $C_n$. |

## Exact Lean 4 Scope

The pure-`Init` Lean 4.36.0 kernel proves:
- Constructive ordered field `Q` (`instOrderedFieldQ`) proving non-vacuity of `OrderedField`.
- $3\times 3$ Schur-complement signature-1 negativity, strict kernel rigidity, and block vanishing (`signature1_negativity_3x3`, `signature1_kernel_rigidity_3x3`, `signature1_block_zero_3x3`).
- All-dimension ($n \ge 1$) Harmonic-Mean Master Theorem, exact pairwise equality `iff`, and rank-1 sufficiency (`harmonic_mean_master_all_n`, `harmonic_mean_equality_iff_all_n`, `harmonic_mean_rank1_sufficiency_all_n`).
- All-dimension ($n \ge 1$) Merris min-column deduction, Merris equality `iff`, and Perron-Frobenius spectral radius bound (`merris_min_column_all_n`, `merris_equality_iff_all_n`, `spectral_radius_perron_bound_all_n`).
- End-to-end concrete permanent harmonic-mean and Merris proofs from raw matrix entries for $n = 2$ and $n = 3$ (`alexandrov3_nonpos_of_orth`, `perm2_harmonic_mean`, `perm3_harmonic_mean_and_merris`).
- Exact all-$m$ arithmetic-mean separation identity and Holens-Djokovic violation $> 1$ for all $m \ge 2$ (`identity_chain_hd_exact_all_m`, `identity_chain_hd_violates_all_m`).

Analytical steps outside the `Init`-only kernel (Courant-Fischer / Weyl eigenvalue continuity in Proposition 2.2 for general $n \ge 4$, Perron-Frobenius eigenvector existence, Lorentzianity of mixed discriminants and mixed volumes, and the matching bijection for $A_m$) are proved in full in `paper/main.tex` and independently verified over exact $\mathbb{Q}$ in `verify/verify_zero_float.py`.
