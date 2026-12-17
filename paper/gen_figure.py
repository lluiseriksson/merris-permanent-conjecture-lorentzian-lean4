#!/usr/bin/env python3
"""
gen_figure.py
Generates publication-quality 2-panel vector figure paper/fig_separation.pdf
illustrating Theorem 1.4 (exponential separation between the Holens-Dokovic
arithmetic mean, the harmonic-mean Lorentzian sum, and Merris's min-column ratio
on the Identity-Chain family A_m in Omega_{3m+5}).
"""

import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def hd_ratio(m):
    n = 3 * m + 5
    return (36.0 * (2.0 ** m) + 3.0 * m - 15.0 + 3.0 * (2.0 ** (-m))) / (n * n)


def merris_ratio(m):
    n = 3 * m + 5
    return (6.0 - 3.0 * (2.0 ** (-(m + 1)))) / n


def harmonic_sum(m):
    left = 2.0 / (6.0 - 3.0 * (2.0 ** (-(m + 1))))
    blocks = sum(3.0 / (3.0 * (2.0 ** (b + 1)) + 1.0 - (2.0 ** (b + 1 - m))) for b in range(m + 1))
    return left + blocks


def column_ratios_norm(m):
    """Return S_c(A_m) / (n * per(A_m)) for c = 1..n."""
    n = 3 * m + 5
    vals = [(6.0 - 3.0 * (2.0 ** (-(m + 1)))) / n] * 2
    for b in range(m + 1):
        val = (3.0 * (2.0 ** (b + 1)) + 1.0 - (2.0 ** (b + 1 - m))) / n
        vals.extend([val] * 3)
    return vals


def main():
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.5,
        "xtick.labelsize": 9,
        "ytick.labelsize": 9,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0), dpi=300)

    # Panel (a): Exponential separation across m = 0..8
    ms = np.arange(0, 9)
    ns = 3 * ms + 5
    hd_vals = [hd_ratio(int(m)) for m in ms]
    hm_vals = [harmonic_sum(int(m)) for m in ms]
    mr_vals = [merris_ratio(int(m)) for m in ms]
    L_inf = 1.0 / 3.0 + sum(3.0 / (3.0 * (2.0 ** (b + 1)) + 1.0) for b in range(80))

    ax1.axhline(1.0, color="#555555", linestyle="--", linewidth=1.0, label="Threshold = 1")
    ax1.axhline(L_inf, color="#2a7f62", linestyle=":", linewidth=1.0, alpha=0.85,
                label=r"$L_\infty \approx 1.2360$")
    ax1.semilogy(ns, hd_vals, "o-", color="#c0392b", linewidth=1.8, markersize=5.2,
                 label=r"Holens-Dokovic $\sigma_{n-1}/(n^2\mathrm{per})$")
    ax1.semilogy(ns, hm_vals, "s-", color="#2a7f62", linewidth=1.8, markersize=5.0,
                 label=r"Harmonic sum $H(A_m) = \sum \mathrm{per}/S_i$")
    ax1.semilogy(ns, mr_vals, "^-", color="#1f5aa6", linewidth=1.8, markersize=5.2,
                 label=r"Merris $\min_i S_i/(n\,\mathrm{per})$")

    # Annotate first Holens-Dokovic violation at m=2, n=11
    ax1.annotate(
        r"$m=2, n=11$: $\frac{543}{484} \approx 1.122$",
        xy=(11, hd_vals[2]), xytext=(12.2, 2.3),
        arrowprops=dict(arrowstyle="->", color="#c0392b", lw=0.9),
        fontsize=8.2, color="#c0392b"
    )
    ax1.set_xlabel(r"Matrix order $n = 3m + 5$")
    ax1.set_ylabel("Normalized ratio (log scale)")
    ax1.set_title(r"(a) Exponential separation on $A_m \in \Omega_{3m+5}$")
    ax1.set_xticks(ns)
    ax1.grid(True, which="major", linestyle=":", alpha=0.35)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

    # Panel (b): Column profile S_i / (n per(A_m)) for m=2 (n=11) and m=3 (n=14)
    c2 = column_ratios_norm(2)
    c3 = column_ratios_norm(3)
    x2 = np.linspace(0, 1, len(c2))
    x3 = np.linspace(0, 1, len(c3))

    ax2.axhline(1.0, color="#555555", linestyle="--", linewidth=1.0, label="Merris bound = 1")
    ax2.plot(x2, c2, "o-", color="#1f5aa6", linewidth=1.7, markersize=5.0,
             label=r"$m=2$ ($n=11$, HD $= 543/484$)")
    ax2.plot(x3, c3, "D-", color="#c0392b", linewidth=1.7, markersize=4.6,
             label=r"$m=3$ ($n=14$, HD $= 2259/1568$)")
    ax2.fill_between([0, 1], 0, 1.0, color="#eaf3fb", alpha=0.45)
    ax2.text(0.05, 0.12, "Merris-safe region\n" + r"$S_i \leq n\,\mathrm{per}(A_m)$",
             fontsize=8.2, color="#1f5aa6")
    ax2.set_xlabel(r"Normalized column index $(i-1)/(n-1)$")
    ax2.set_ylabel(r"Column ratio $S_i(A_m) / (n\,\mathrm{per}(A_m))$")
    ax2.set_title(r"(b) Column-minor profile: harmonic vs. arithmetic mean")
    ax2.set_ylim(0, max(c3) * 1.12)
    ax2.grid(True, linestyle=":", alpha=0.35)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)

    fig.tight_layout(pad=1.2)
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "fig_separation.pdf")
    fig.savefig(out_path, bbox_inches="tight")
    print(f"Wrote {out_path}")


if __name__ == "__main__":
    main()
