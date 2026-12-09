#!/usr/bin/env python3
"""Generate 3 publication-grade STIX vector PDF figures for Erdős Problem #36
(Exact-Q Zero-Discretization-Error Fiber-Slicing Box-Diagonal SDP)."""
import os
import json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "stix",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.linewidth": 0.8,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

BASE = "/srv/work/lenovo-dell/hilo1-cycle36-erdos36"
OUT_DIR = os.path.join(BASE, "paper_pack", "figs")
os.makedirs(OUT_DIR, exist_ok=True)

# Load verified witnesses
w80 = np.load(os.path.join(BASE, "witness_clarabel_N80.npz"))
w160 = np.load(os.path.join(BASE, "witness_newton_N160.npz"))
w320 = np.load(os.path.join(BASE, "witness_newton_N320.npz"))
w640 = np.load(os.path.join(BASE, "witness_clean_N640.npz"))
wr1 = np.load(os.path.join(BASE, "witness_r1_newton_N240.npz"))

with open(os.path.join(BASE, "paper_pack", "data", "verification_summary.json")) as f:
    vsum = json.load(f)

NAVY = "#1B365D"
CRIMSON = "#B22222"
TEAL = "#007A78"
AMBER = "#C87A19"
SLATE = "#4A5568"
LIGHT_BG = "#F7FAFC"

# ==============================================================================
# FIGURE 1: Historical Progression + O(1/N^2) vs O(1/N) Convergence
# ==============================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), gridspec_kw={"width_ratios": [1.15, 1.0]})

# Panel A: Historical progression (focus window 0.3788 to 0.38105)
labels = [
    "White (2022)\n(quadratic LP)",
    "Kim–Pilanci (2026)\n(Fourier SDP)",
    "ARR-2026-4NZ1...\n(pure Fourier, exact $\\mathbb{Q}$)",
    "Pure-Fourier Ceiling\n(asymptotic limit)",
    "This Work: All $f$\n(exact $\\mathbb{Q}$, $N=640$)",
    "This Work: Symmetric\n(exact $\\mathbb{Q}$, $s=0$)",
    "This Work: Box-SDP\n(cont. limit $N\\to\\infty$)",
    "Haugland / AlphaEvolve\n(upper bound)",
]
vals = [
    0.379005,
    0.379120,
    0.380520,
    0.380540,
    0.380580,
    0.3805892,
    0.3806291,
    0.380856,
]
colors = [SLATE, SLATE, "#3B6EA5", "#718096", TEAL, NAVY, "#2B6CB0", CRIMSON]
y_pos = np.arange(len(labels))

# Zoomed horizontal bar chart anchored at 0.3788
base_x = 0.3788
bars = ax1.barh(y_pos, [v - base_x for v in vals], left=base_x, height=0.62,
                color=colors, edgecolor="#1A202C", linewidth=0.55, alpha=0.92)
ax1.axvline(0.380540, color="#718096", linestyle=":", linewidth=1.1, zorder=1)
ax1.axvline(0.380580, color=TEAL, linestyle="--", linewidth=1.0, zorder=1)
ax1.axvline(0.380856, color=CRIMSON, linestyle="-.", linewidth=1.0, zorder=1)

for idx, (bar, v) in enumerate(zip(bars, vals)):
    weight = "bold" if idx in (4, 5, 6) else "normal"
    col = CRIMSON if idx == 7 else (NAVY if idx in (4, 5, 6) else "#2D3748")
    txt = f"{v:.6f}" if idx < 7 else f"{v:.6f} (UB)"
    ax1.text(v + 0.00004, bar.get_y() + bar.get_height() / 2.0, txt,
             va="center", ha="left", fontsize=7.9, fontweight=weight, color=col)

ax1.set_yticks(y_pos)
ax1.set_yticklabels(labels, fontsize=8.0)
ax1.invert_yaxis()
ax1.set_xlim(base_x, 0.38148)
ax1.set_xlabel(r"Erd\H{o}s Minimum Overlap Constant $C_{\mathrm{Erd\H{o}s36}}$")
ax1.set_title(r"(a) Lower-Bound Progression vs. Pure-Fourier Ceiling")
ax1.grid(axis="x", linestyle="--", alpha=0.35)
ax1.spines["top"].set_visible(False)
ax1.spines["right"].set_visible(False)

# Panel B: Convergence vs 1/N
# Discrete Box-SDP (Clarabel 10^-13)
N_disc = np.array([40.0, 80.0, 120.0])
v_disc = np.array([0.3807003982, 0.3806482085, 0.3806376158])
# Fit c_inf + a/N^2
X_d = np.vstack([np.ones_like(N_disc), 1.0 / (N_disc ** 2)]).T
coef_d, *_ = np.linalg.lstsq(X_d, v_disc, rcond=None)
c_inf = coef_d[0]

# Exact Zero-Error Fiber-Slicing at s=0
N_fib = np.array([80.0, 160.0, 320.0, 640.0])
v_fib = np.array([
    float(w80["cert_lb"]) + float(w80["kappa"]) * (float(w80["s_max"]) ** 2),
    float(w160["cert_lb"]) + float(w160["kappa"]) * (float(w160["s_max"]) ** 2),
    float(w320["cert_lb"]) + float(w320["kappa"]) * (float(w320["s_max"]) ** 2),
    float(vsum["suites"]["S2_REGIME0_N640"]["lb_at_s0_decimal"]),
])

invN_grid = np.linspace(0.0, 0.026, 300)
ax2.plot(invN_grid, coef_d[0] + coef_d[1] * (invN_grid ** 2),
         color=NAVY, linestyle="--", linewidth=1.2, alpha=0.85,
         label=rf"Discrete Box-SDP $O(1/N^2)$ fit ($\to {c_inf:.6f}$)")
ax2.scatter(1.0 / N_disc, v_disc, color=NAVY, s=42, zorder=5, marker="s",
            label="Clarabel discrete Box-SDP ($N=40,80,120$)")

# Linear O(1/N) guide for fiber slicing
X_f = np.vstack([np.ones_like(N_fib), 1.0 / N_fib]).T
coef_f, *_ = np.linalg.lstsq(X_f, v_fib, rcond=None)
ax2.plot(invN_grid[invN_grid <= 0.0135], coef_f[0] + coef_f[1] * invN_grid[invN_grid <= 0.0135],
         color=TEAL, linestyle="-", linewidth=1.3, alpha=0.85,
         label=rf"Fiber-slicing $O(1/N)$ trend ($\to {coef_f[0]:.6f}$)")
ax2.scatter(1.0 / N_fib, v_fib, color=TEAL, s=46, zorder=6, marker="o",
            edgecolor="white", linewidth=0.6,
            label=r"Zero-error fiber-slicing ($s=0$, $N=80\text{--}640$)")

ax2.axhline(0.380540, color="#718096", linestyle=":", linewidth=1.2, label="Pure-Fourier ceiling (0.380540)")
ax2.axhline(0.380580, color=AMBER, linestyle="--", linewidth=1.1, label=r"Certified all-$f$ bound $19029/50000$")
ax2.scatter([0.0], [c_inf], color=CRIMSON, s=55, marker="*", zorder=7,
            label=rf"Continuous Box-SDP limit ($0.380629$)")

ax2.annotate(r"$N=640$: $0.3805892$", xy=(1.0/640.0, v_fib[-1]),
             xytext=(0.0055, 0.380597), fontsize=8.0, fontweight="bold", color=TEAL,
             arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.9))

ax2.set_xlim(-0.0008, 0.0265)
ax2.set_ylim(0.38028, 0.38073)
ax2.set_xlabel(r"Inverse Grid Resolution $1/N$ ($\Delta = 2/N$)")
ax2.set_ylabel(r"Lower Bound Value")
ax2.set_title(r"(b) Two-Sided Convergence to the Continuous Box-SDP Limit")
ax2.grid(True, linestyle="--", alpha=0.35)
ax2.legend(loc="lower left", frameon=True, facecolor="white", framealpha=0.92, fontsize=7.4)
ax2.spines["top"].set_visible(False)
ax2.spines["right"].set_visible(False)

fig.tight_layout(w_pad=1.8)
fig.savefig(os.path.join(OUT_DIR, "fig1_record_and_convergence.pdf"), bbox_inches="tight")
plt.close(fig)

# ==============================================================================
# FIGURE 2: Free-Boundary Box Multiplier w*(x) & Optimal Shift Kernels nu*, eta*
# ==============================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 3.9))

# Panel A: w*(x) / Delta from witness_clean_N640.npz
N640 = int(w640["N"])
Delta640 = 2.0 / N640
w_half = w640["w_m"]  # length 321, j = 0..320 corresponding to x_j = -1 + j*Delta in [-1, 0]
# Mirror to full [-1, 1]: j=0..320 then 319..0
w_full = np.concatenate([w_half, w_half[-2::-1]])
x_full = np.linspace(-1.0, 1.0, N640 + 1)
# Convert discrete weight to continuous density w(x) = w_j / Delta (note endpoint j=0,N have 1/12 vs 1/4, plot interior density)
w_dens = w_full / Delta640

ax1.axvspan(-0.75, 0.75, color="#EDF2F7", alpha=0.8, label=r"Inactive interior ($w^*(x)\approx 0$, $|x|\lesssim 0.75$)")
ax1.axvspan(-1.0, -0.75, color="#E6FFFA", alpha=0.65, label=r"Saturated wings ($w^*(x)>0$, $|x|\in[0.75,1]$)")
ax1.axvspan(0.75, 1.0, color="#E6FFFA", alpha=0.65)
ax1.plot(x_full[1:-1], w_dens[1:-1], color=NAVY, linewidth=1.7,
         label=r"Optimal box multiplier $w^*(x)/\Delta$ ($N=640$)")
ax1.axvline(-0.75, color=TEAL, linestyle="--", linewidth=1.0)
ax1.axvline(0.75, color=TEAL, linestyle="--", linewidth=1.0)

ax1.annotate(r"Free boundary $x_0 \approx 0.75$", xy=(0.75, 0.015),
             xytext=(0.18, 0.12), fontsize=8.3, fontweight="bold", color=TEAL,
             arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.0))

ax1.set_xlim(-1.02, 1.02)
ax1.set_ylim(-0.008, float(w_dens[1:-1].max()) * 1.15)
ax1.set_xlabel(r"Spatial Coordinate $x \in [-1, 1]$")
ax1.set_ylabel(r"Dual Box Multiplier Density $w^*(x)/\Delta$")
ax1.set_title(r"(a) Free-Boundary Phase Transition in Box Multiplier $w^*(x)$")
ax1.grid(True, linestyle="--", alpha=0.35)
ax1.legend(loc="upper center", frameon=True, facecolor="white", framealpha=0.92, fontsize=7.6)
ax1.spines["top"].set_visible(False)
ax1.spines["right"].set_visible(False)

# Panel B: Optimal even shift density nu*(t)/Delta (N=640) and asymmetric odd perturbation eta*(t)/Delta (Regime 1, N=240)
nu640 = w640["nu"]  # length 641, k = 0..640 -> t_k = k * Delta in [0, 2]
t640 = np.arange(len(nu640)) * Delta640
nu640_dens = nu640 / Delta640

N240 = int(wr1["N"])
Delta240 = 2.0 / N240
nu_r1 = wr1["nu_e"]
eta_r1 = wr1["eta"]
t240 = np.arange(len(nu_r1)) * Delta240
nu_r1_dens = nu_r1 / Delta240
eta_r1_dens = eta_r1 / Delta240

ax2.plot(t640, nu640_dens, color=NAVY, linewidth=1.7,
         label=r"Regime 0 even kernel $\nu_e^*(t)/\Delta$ ($N=640$)")
ax2.plot(t240, nu_r1_dens, color=TEAL, linewidth=1.3, linestyle="--",
         label=r"Regime 1 even kernel $\nu_e^*(t)/\Delta$ ($N=240$)")
ax2.fill_between(t240, 0.0, eta_r1_dens, color=CRIMSON, alpha=0.22)
ax2.plot(t240, eta_r1_dens, color=CRIMSON, linewidth=1.5,
         label=r"Regime 1 odd tilt $\eta^*(t)/\Delta$ ($\|\eta^*\|_1 = 0.281$)")

ax2.axvline(1.0, color=SLATE, linestyle=":", linewidth=1.0)
ax2.text(1.03, 1.55, r"Support cutoff $t \approx 1$", fontsize=8.0, color=SLATE)
ax2.set_xlim(-0.02, 1.45)
ax2.set_ylim(-0.06, float(nu640_dens.max()) * 1.15)
ax2.set_xlabel(r"Shift Magnitude $t = k\Delta \in [0, 2]$")
ax2.set_ylabel(r"Shift Measure Density")
ax2.set_title(r"(b) Dual Shift Kernels $\nu_e^*(t)$ and Linear-Tilt Profile $\eta^*(t)$")
ax2.grid(True, linestyle="--", alpha=0.35)
ax2.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.92, fontsize=7.6)
ax2.spines["top"].set_visible(False)
ax2.spines["right"].set_visible(False)

fig.tight_layout(w_pad=1.8)
fig.savefig(os.path.join(OUT_DIR, "fig2_free_boundary_and_kernels.pdf"), bbox_inches="tight")
plt.close(fig)

# ==============================================================================
# FIGURE 3: Complete Three-Regime Continuum Envelope & V-Cusp Zoom
# ==============================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0), gridspec_kw={"width_ratios": [1.15, 1.0]})

# Exact certified coefficients from verification_summary.json
c0_r0 = float(vsum["suites"]["S2_REGIME0_N640"]["lb_at_s0_decimal"])
kap_r0 = float(vsum["suites"]["S2_REGIME0_N640"]["kappa_decimal"])

C0_r1 = float(vsum["suites"]["S3_REGIME1_N240"]["C0_decimal"])
alp_r1 = float(vsum["suites"]["S3_REGIME1_N240"]["alpha_decimal"])
kap_r1 = float(vsum["suites"]["S3_REGIME1_N240"]["kappa_decimal"])

s_r0 = np.linspace(0.0, 1.0 / 300.0, 200)
b_r0 = c0_r0 - kap_r0 * (s_r0 ** 2)

s_r1 = np.linspace(1.0 / 300.0, 11.0 / 50.0, 400)
b_r1 = C0_r1 + alp_r1 * s_r1 - kap_r1 * (s_r1 ** 2)

s_r2 = np.linspace(11.0 / 50.0, 0.32, 200)
b_r2 = 1.0 / np.sqrt(8.0 - 24.0 * (s_r2 ** 2))

# Panel A: Global three-regime envelope over s in [0, 0.30]
ax1.plot(s_r0, b_r0, color=NAVY, linewidth=2.2, label=r"Regime 0 ($N=640$): $s \in [0, 1/300]$")
ax1.plot(s_r1, b_r1, color=TEAL, linewidth=2.0, label=r"Regime 1 ($N=240$): $s \in [1/300, 11/50]$")
ax1.plot(s_r2, b_r2, color=AMBER, linewidth=2.0, label=r"Regime 2 (Moser): $s \in [11/50, 1/2]$")
ax1.axhline(0.380580, color=CRIMSON, linestyle="--", linewidth=1.2,
            label=r"Certified global floor $19029/50000 = 0.38058$")
ax1.axvline(11.0 / 50.0, color=SLATE, linestyle=":", linewidth=0.9)
ax1.fill_between(s_r1, 0.380580, b_r1, color=TEAL, alpha=0.10)
ax1.fill_between(s_r2, 0.380580, b_r2, color=AMBER, alpha=0.10)

ax1.text(0.11, 0.3890, r"Peak $\approx 0.38854$" + "\n" + r"($s \approx 0.112$)",
         ha="center", fontsize=8.0, color=TEAL, fontweight="bold")
ax1.text(0.223, 0.3812, r"$s_1 = 11/50$", fontsize=8.0, color=SLATE)
ax1.set_xlim(-0.005, 0.30)
ax1.set_ylim(0.3798, 0.3935)
ax1.set_xlabel(r"First-Moment Asymmetry $s(f) = \left|\int_{-1}^{1} x\,(f(x)-\frac{1}{2})\,dx\right|$")
ax1.set_ylabel(r"Exact-$\mathbb{Q}$ Certified Lower Bound on $M(f)$")
ax1.set_title(r"(a) Complete Three-Regime Continuum Envelope")
ax1.grid(True, linestyle="--", alpha=0.35)
ax1.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.93, fontsize=7.6)
ax1.spines["top"].set_visible(False)
ax1.spines["right"].set_visible(False)

# Panel B: Zoom near s = 0 showing handoff at s0 = 1/300 and extremizer trapping at s = 0.0052
s_z0 = np.linspace(0.0, 0.0045, 200)
b_z0 = c0_r0 - kap_r0 * (s_z0 ** 2)
s_z1 = np.linspace(0.0028, 0.0065, 200)
b_z1 = C0_r1 + alp_r1 * s_z1 - kap_r1 * (s_z1 ** 2)
# Pure Fourier V-cusp slope reference (~0.075 from ARR-2026-4NZ1)
b_pf = 0.380520 + 0.075 * np.maximum(0.0, s_z1 - 0.0030)

ax2.plot(s_z0[s_z0 <= 1/300], b_z0[s_z0 <= 1/300], color=NAVY, linewidth=2.3,
         label=r"Regime 0 active ($[0, 1/300]$)")
ax2.plot(s_z0[s_z0 > 1/300], b_z0[s_z0 > 1/300], color=NAVY, linewidth=1.0, linestyle=":", alpha=0.5)
ax2.plot(s_z1[s_z1 >= 1/300], b_z1[s_z1 >= 1/300], color=TEAL, linewidth=2.3,
         label=r"Regime 1 active (slope $\alpha = 0.1505$)")
ax2.plot(s_z1[s_z1 < 1/300], b_z1[s_z1 < 1/300], color=TEAL, linewidth=1.0, linestyle=":", alpha=0.5)
ax2.plot(s_z1, b_pf, color="#718096", linewidth=1.2, linestyle="-.",
         label=r"Pure-Fourier V-cusp ref. (slope $\approx 0.075$)")

ax2.axhline(0.380580, color=CRIMSON, linestyle="--", linewidth=1.2, label=r"Global floor $19029/50000 = 0.38058$")
ax2.axhline(0.380540, color="#718096", linestyle=":", linewidth=1.0, label="Pure-Fourier ceiling (0.38054)")
ax2.axhline(0.380856, color="#8B0000", linestyle="-.", linewidth=1.1, label="Standing UB (0.380856)")
ax2.axvline(1.0 / 300.0, color=NAVY, linestyle="--", linewidth=0.9, alpha=0.7)
ax2.axvline(0.0052, color=TEAL, linestyle="--", linewidth=0.9, alpha=0.7)

ax2.scatter([0.0, 1.0/300.0, 1.0/300.0, 0.0052],
            [c0_r0, c0_r0 - kap_r0/(300.0**2), C0_r1 + alp_r1/300.0 - kap_r1/(300.0**2),
             C0_r1 + alp_r1*0.0052 - kap_r1*(0.0052**2)],
            color=[NAVY, NAVY, TEAL, CRIMSON], s=36, zorder=6)

ax2.annotate(r"Handoff $s_0 = 1/300$" + "\n" + r"($0.3805818 \to 0.3806040$)",
             xy=(1.0/300.0, 0.380582), xytext=(0.0005, 0.380645),
             fontsize=7.6, color=NAVY, fontweight="bold",
             arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.9))
ax2.annotate(r"Extremizer trap" + "\n" + r"$|s(f^*)| < 0.0052$",
             xy=(0.0052, 0.380874), xytext=(0.0029, 0.380905),
             fontsize=7.6, color=CRIMSON, fontweight="bold",
             arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.9))

ax2.set_xlim(-0.0002, 0.0063)
ax2.set_ylim(0.38051, 0.38096)
ax2.set_xlabel(r"First-Moment Asymmetry $s(f)$ (Near-Symmetric Zoom)")
ax2.set_ylabel(r"Lower Bound Value")
ax2.set_title(r"(b) Handoff at $s_0 = 1/300$ and $2\times$-Steeper V-Cusp Trap")
ax2.grid(True, linestyle="--", alpha=0.35)
ax2.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.93, fontsize=7.0)
ax2.spines["top"].set_visible(False)
ax2.spines["right"].set_visible(False)

fig.tight_layout(w_pad=1.8)
fig.savefig(os.path.join(OUT_DIR, "fig3_three_regime_vcusp.pdf"), bbox_inches="tight")
plt.close(fig)

print("FIGURES_GENERATED_OK")
for fn in sorted(os.listdir(OUT_DIR)):
    p = os.path.join(OUT_DIR, fn)
    print(f"  {fn}: {os.path.getsize(p)} bytes")
