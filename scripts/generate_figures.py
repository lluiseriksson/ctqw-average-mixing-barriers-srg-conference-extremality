"""Generate 3 publication-grade 300-DPI figures for Paper 128."""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.3,
    "ytick.labelsize": 9,
    "figure.dpi": 300,
    "savefig.dpi": 300,
})


def fig1_cesaro_return_barrier_and_imbalance() -> None:
    c15 = json.loads((CERT_DIR / "cert15_srg_16_graph_mixing_atlas.json").read_text(encoding="utf-8"))
    graphs = c15["graphs"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.4))

    # Panel A: Universal Cesaro diagonal return barrier M_uu vs lower bound (n^2 - 2n + 3)/(2n^2)
    ns_curve = np.linspace(5, 250, 400)
    lb_curve = (ns_curve**2 - 2 * ns_curve + 3) / (2 * ns_curve**2)
    unif_curve = 1.0 / ns_curve

    ax1.plot(ns_curve, lb_curve, "-", color="#1f77b4", lw=2.0,
             label=r"Conference barrier $\frac{n^2 - 2n + 3}{2n^2} \to \frac{1}{2}$")
    ax1.plot(ns_curve, unif_curve, "--", color="#7f7f7f", lw=1.4, label=r"Uniform target $1/n$")
    ax1.fill_between(ns_curve, unif_curve, lb_curve, color="#fde0dd", alpha=0.35,
                     label="Forbidden Ces\u00e0ro region")

    conf_x, conf_y, non_x, non_y = [], [], [], []
    for g in graphs:
        md = float(Fraction(g["M_diag"]))
        if g["is_conference"]:
            conf_x.append(g["n"])
            conf_y.append(md)
        else:
            non_x.append(g["n"])
            non_y.append(md)

    ax1.scatter(conf_x, conf_y, s=65, marker="o", color="#2ca02c", edgecolor="black", lw=0.7, zorder=5,
                label="Conference SRGs (tight equality)")
    ax1.scatter(non_x, non_y, s=55, marker="s", color="#d62728", edgecolor="black", lw=0.6, zorder=5,
                label="Non-conference SRGs (strict excess)")
    ax1.annotate("Ternary Golay\n(243, 110, 37, 60)", xy=(235, 16295 / 19683), xytext=(28, 0.78),
                 arrowprops=dict(arrowstyle="->", color="#99000d", lw=1.2), fontsize=8.0, fontweight="bold", color="#99000d")
    ax1.annotate("Higman-Sims\n(100, 22, 0, 6)", xy=(96, 3207 / 5000), xytext=(24, 0.63),
                 arrowprops=dict(arrowstyle="->", color="#333333", lw=1.1), fontsize=8.0)
    ax1.set_xscale("log")
    ax1.set_xlabel(r"Vertex count $n$ (log scale)")
    ax1.set_ylabel("Ces\u00e0ro average return probability $\\widehat{M}_{uu}$")
    ax1.set_title("(a) Universal Ces\u00e0ro Return Barrier & Conference Extremality")
    ax1.set_xlim(4.2, 310)
    ax1.set_ylim(0.0, 0.92)
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="lower right", framealpha=0.92, fontsize=7.6)

    # Panel B: Complement sign-flip of off-diagonal imbalance n * (M_adj - M_nonadj)
    c2 = json.loads((CERT_DIR / "cert02_complement_sign_flip.json").read_text(encoding="utf-8"))
    names = [p["graph"] for p in c2["pairs"]]
    vals_g = [float(Fraction(p["imbalance_G"])) * 1000.0 for p in c2["pairs"]]
    vals_gc = [float(Fraction(p["imbalance_Gc"])) * 1000.0 for p in c2["pairs"]]
    y = np.arange(len(names))
    h = 0.34
    ax2.barh(y + h / 2, vals_g, height=h, color="#1f77b4", edgecolor="black", lw=0.7, label=r"$G$")
    ax2.barh(y - h / 2, vals_gc, height=h, color="#ff7f0e", edgecolor="black", lw=0.7, label=r"Complement $\overline{G}$")
    ax2.axvline(0.0, color="black", lw=1.0)
    ax2.set_yticks(y)
    ax2.set_yticklabels(names, fontsize=8.8)
    ax2.set_xlabel(r"Off-diagonal imbalance $10^3 (\widehat{M}_{\mathrm{adj}} - \widehat{M}_{\mathrm{nonadj}})$")
    ax2.set_title(r"(b) Exact Complement Sign-Flip Law (Theorem 1)")
    ax2.grid(axis="x", alpha=0.25)
    ax2.legend(loc="upper left", framealpha=0.92, fontsize=8.3)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_cesaro_return_barrier_and_imbalance.png", bbox_inches="tight")
    plt.close(fig)


def fig2_t_family_diophantine_and_uam_gap() -> None:
    c3 = json.loads((CERT_DIR / "cert03_infinite_t_family_atlas.json").read_text(encoding="utf-8"))
    fam = c3["family"][:8]
    ts = [r["t"] for r in fam]
    ns = [r["n"] for r in fam]
    ab_rhs = [r["t"] * (4 * r["t"] + 3) * (r["t"] * (4 * r["t"] + 3) + 3) / 2.0 for r in fam]
    max_c1_abs = [-float(Fraction(r["max_c1_on_minus1_1"])) for r in fam]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.3))

    # Panel A: Absolute bound dichotomy t=1 (fails) vs t>=2 (passes)
    ax1.plot(ts, ns, "o-", color="#d62728", lw=2.0, ms=6.5, label=r"Vertex count $n(t) = (t+1)(4t+1)^2$")
    ax1.plot(ts, ab_rhs, "s--", color="#2ca02c", lw=2.0, ms=6.5, label=r"Absolute bound $m_s(m_s+3)/2$")
    ax1.annotate(r"$t=1$: $n=50 > 35$ (ruled out)", xy=(1, 50), xytext=(2.0, 42),
                 arrowprops=dict(arrowstyle="->", color="#99000d", lw=1.2), fontsize=8.3, color="#99000d", fontweight="bold")
    ax1.annotate(r"$t=2$: Ternary Golay ($243 \leq 275$)", xy=(2, 243), xytext=(2.9, 180),
                 arrowprops=dict(arrowstyle="->", color="#1b7837", lw=1.2), fontsize=8.3, color="#1b7837", fontweight="bold")
    ax1.set_yscale("log")
    ax1.set_xlabel(r"Family parameter $t$")
    ax1.set_ylabel("Vertex count / absolute bound (log scale)")
    ax1.set_title(r"(a) Infinite Off-Diagonal Uniform Family: Absolute Bound Dichotomy")
    ax1.set_xticks(ts)
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="upper left", framealpha=0.92, fontsize=8.0)

    # Panel B: Universal UAM impossibility distance |max c_1(c_3)| > 1 on [-1, 1]
    ax2.plot(ts, max_c1_abs, "D-", color="#9467bd", lw=2.0, ms=6.5,
             label=r"$-\max_{c_3 \in [-1,1]} c_1(c_3) = \frac{16t^3 + 8t^2 + t - 1}{2}$")
    ax2.axhline(1.0, color="black", ls="--", lw=1.4, label=r"UAM feasibility threshold ($|c_1| \leq 1$)")
    ax2.axhspan(0.5, 1.0, color="#2ca02c", alpha=0.14)
    for t_val, y_val in zip(ts[:4], max_c1_abs[:4]):
        ax2.text(t_val, y_val * 1.25, f"{y_val:.1f}", ha="center", va="bottom", fontsize=8.0, fontweight="bold")
    ax2.set_yscale("log")
    ax2.set_xlabel(r"Family parameter $t$")
    ax2.set_ylabel(r"Minimum violation magnitude $|c_1|$ (log scale)")
    ax2.set_title(r"(b) Unconditional UAM Empty-Polytope Obstruction (All $t \geq 1$)")
    ax2.set_xticks(ts)
    ax2.set_ylim(0.5, 1.2e4)
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="upper left", framealpha=0.92, fontsize=8.0)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_t_family_diophantine_and_uam_gap.png", bbox_inches="tight")
    plt.close(fig)


def fig3_uam_moment_line_polytope_atlas() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.4))

    # Panel A: Moment lines c_1(c_3), c_2(c_3) vs [-1, 1]^2 box for Petersen, Clebsch, Paley(9), Schlafli
    c3 = np.linspace(-1.05, 0.2, 300)
    ax1.axhspan(-1.0, 1.0, color="#2ca02c", alpha=0.10, label=r"Valid cosine band $[-1, +1]$")
    ax1.axhline(-1.0, color="#2ca02c", ls="--", lw=1.2)
    ax1.axhline(1.0, color="#2ca02c", ls="--", lw=1.2)
    ax1.axvline(-1.0, color="black", ls=":", lw=1.1)

    # Paley(9): c1=c2=-3/2 - 2*c3
    ax1.plot(c3, -1.5 - 2.0 * c3, "-", color="#1f77b4", lw=2.0, label=r"Paley(9): $c_1=c_2=-\frac{3}{2}-2c_3$")
    # Petersen: c1 = -20/9 - 16/9*c3, c2 = -11/9 - 25/9*c3
    ax1.plot(c3, -20 / 9 - (16 / 9) * c3, "-", color="#2ca02c", lw=1.9, label=r"Petersen $c_1$ (feasible $[-4/5, -11/16]$)")
    ax1.plot(c3, -11 / 9 - (25 / 9) * c3, "--", color="#2ca02c", lw=1.7, label=r"Petersen $c_2$")
    # Clebsch/Shrikhande: c1 = -4 - 3*c3, c2 = -3 - 4*c3 -> meets at (-1, -1) and (-1, +1)!
    ax1.plot(c3, -4.0 - 3.0 * c3, "-", color="#ff7f0e", lw=1.9, label=r"Clebsch/$L_2(4)$ $c_1$ (IUM at $c_3=-1$)")
    ax1.plot(c3, -3.0 - 4.0 * c3, "--", color="#ff7f0e", lw=1.7, label=r"Clebsch/$L_2(4)$ $c_2 = -3 - 4c_3$")
    ax1.scatter([-1.0, -1.0], [-1.0, 1.0], s=75, color="#ff7f0e", edgecolor="black", zorder=6)
    # Schlafli: c2 = -15/2 - 5*c3 (always <= -5/2 < -1!)
    ax1.plot(c3, -7.5 - 5.0 * c3, "-", color="#d62728", lw=2.0, label="Schl\u00e4fli $c_2$ (always $\\leq -5/2 < -1$)")

    ax1.set_xlim(-1.05, 0.15)
    ax1.set_ylim(-4.6, 3.0)
    ax1.set_xlabel(r"Cosine moment $c_3 = \mathbb{E}[\cos((r - s)T)]$")
    ax1.set_ylabel(r"Affine moment line $c_1(c_3),\, c_2(c_3)$")
    ax1.set_title(r"(a) Exact Affine Moment Lines & $[-1, 1]^3$ Polytope Gate")
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="upper right", framealpha=0.94, fontsize=7.2)

    # Panel B: 16x16 Hadamard IUM involution U = 2E_r - I on Clebsch SRG(16, 5, 0, 2)
    A = np.zeros((16, 16), dtype=int)
    for x in range(16):
        for y in range(16):
            d = bin(x ^ y).count("1")
            if d == 1 or d == 4:
                A[x, y] = 1
    Er = (A + 3.0 * np.eye(16) - 0.5 * np.ones((16, 16))) / 4.0
    U = 2.0 * Er - np.eye(16)
    im = ax2.imshow(U, cmap="coolwarm", vmin=-0.3, vmax=0.3, interpolation="nearest")
    ax2.set_title(r"(b) Clebsch IUM Matrix $2E_1 - I_{16} \in \{\pm \frac{1}{4}\}^{16\times 16}$ ($t = \pi/4$)")
    ax2.set_xlabel(r"Vertex index $y \in \mathbb{F}_2^4$")
    ax2.set_ylabel(r"Vertex index $x \in \mathbb{F}_2^4$")
    cbar = fig.colorbar(im, ax=ax2, fraction=0.046, pad=0.04, ticks=[-0.25, 0.25])
    cbar.ax.set_yticklabels([r"$-1/4$", r"$+1/4$"])

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_uam_moment_line_polytope_atlas.png", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    fig1_cesaro_return_barrier_and_imbalance()
    fig2_t_family_diophantine_and_uam_gap()
    fig3_uam_moment_line_polytope_atlas()
    print("GENERATED_3_FIGURES_PAPER128")
