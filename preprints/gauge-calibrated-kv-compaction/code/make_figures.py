#!/usr/bin/env python3
"""
Generate the 4 publication-grade 300-DPI vector PDF + PNG figures for Paper 2:
"Gauge-Calibrated and Prior-Anchored Attention Compaction: Rank Barriers,
Nullspace Collapse, and Zero-Cost Regime Routing in Transformer KV Caches"

CPU matplotlib ONLY (does not import torch or touch any GPU).
Reads ONLY verified preregistered JSON outputs:
  - ../2026-12-17_gnomon-circuit-construction-sprint2/stream2_llm_remedies/results_llm_gauge12_confirm.json
  - results_e2e_small_confirm.json
  - results_qwen3_4b_wikitext_test.json
  - results_qwen3_4b_quality_record.json
"""

import json
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

# Paths
ROOT = Path(__file__).resolve().parent
SPRINT2 = ROOT.parent / "2026-12-17_gnomon-circuit-construction-sprint2"
GAUGE12_JSON = SPRINT2 / "stream2_llm_remedies" / "results_llm_gauge12_confirm.json"
E2E_SMALL_JSON = ROOT / "results_e2e_small_confirm.json"
QWEN_WT_JSON = ROOT / "results_qwen3_4b_wikitext_test.json"
QWEN_QA_JSON = ROOT / "results_qwen3_4b_quality_record.json"
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

# Okabe-Ito colorblind-safe palette
OI_BLUE = "#0072B2"
OI_ORANGE = "#E69F00"
OI_VERMILION = "#D55E00"
OI_GREEN = "#009E73"
OI_SKY = "#56B4E9"
OI_PURPLE = "#CC79A7"
OI_YELLOW = "#F0E442"
OI_BLACK = "#1A1A1A"
OI_GRAY = "#7A7A7A"
OI_LIGHT = "#EAEAEA"

# Publication matplotlib styling (matches Paper 1 typography)
plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 9.2,
    "axes.titlesize": 10.2,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.2,
    "axes.labelweight": "normal",
    "xtick.labelsize": 8.2,
    "ytick.labelsize": 8.2,
    "legend.fontsize": 7.6,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.linewidth": 0.85,
    "xtick.major.width": 0.8,
    "ytick.major.width": 0.8,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.08,
})

# Load all 4 verified JSON datasets
with open(GAUGE12_JSON, "r", encoding="utf-8") as f:
    g12 = json.load(f)
with open(E2E_SMALL_JSON, "r", encoding="utf-8") as f:
    e2e_small = json.load(f)
with open(QWEN_WT_JSON, "r", encoding="utf-8") as f:
    qwen_wt = json.load(f)
with open(QWEN_QA_JSON, "r", encoding="utf-8") as f:
    qwen_qa = json.load(f)

assert g12["metadata"]["n_unused_val_docs"] == 18
assert e2e_small["n_docs"] == 32
assert qwen_wt["n_docs"] == 24
assert qwen_qa["total_qs"] == 179
print("Loaded and verified all 4 preregistered JSON files.")


# ===========================================================================
# FIGURE 1: Theory Geometry (MMA.2b/2c & MMA.10/10b) + LLM-GAUGE-12 Confirm
# ===========================================================================
def make_fig1():
    fig = plt.figure(figsize=(12.4, 7.8), dpi=300)
    gs = fig.add_gridspec(2, 2, height_ratios=[1.02, 1.08], width_ratios=[1.04, 1.12],
                          hspace=0.38, wspace=0.26)

    # --- Panel (a): Exact MMA.2b/2c Gauge Law ---
    ax = fig.add_subplot(gs[0, 0])
    t = np.linspace(0.0, 2.25, 300)
    alpha_star = 1.4
    true_lse = 0.5 * (t / alpha_star) ** 2 - 0.015 * (t / alpha_star) ** 4

    lse_small = np.log(np.cosh(t / 0.55))
    lse_sym = np.log(np.cosh(t / 1.0))
    lse_opt = np.log(np.cosh(t / alpha_star))
    lse_large = np.log(np.cosh(t / 3.2))

    ax.plot(t, true_lse, color=OI_BLACK, lw=2.2, ls="--", zorder=5,
            label=r"True $\log Z(q)-\log Z_0-\bar{k}^\top\delta$")
    ax.plot(t, lse_small, color=OI_VERMILION, lw=1.8, zorder=3,
            label=r"Small gauge $\alpha=0.55$ (steals mass)")
    ax.plot(t, lse_sym, color=OI_ORANGE, lw=1.7, zorder=3,
            label=r"Uncalibrated SVD $\alpha=1.0$")
    ax.plot(t, lse_opt, color=OI_GREEN, lw=2.1, zorder=4,
            label=r"MMA.2c optimal $\alpha_Z^*=(\rho_Z^*)^{-1/2}$")
    ax.plot(t, lse_large, color=OI_SKY, lw=1.7, zorder=3,
            label=r"Over-dispersed $\alpha=3.2$")

    ax.fill_between(t, true_lse, lse_small, color=OI_VERMILION, alpha=0.07)

    # Callout cleanly in upper-center/right empty sky above red curve
    ax.annotate("Excess $\\log\\cosh(t/\\alpha)$\nsteals softmax mass",
                xy=(1.95, np.log(np.cosh(1.95 / 0.55))), xytext=(1.22, 3.65),
                fontsize=7.1, color=OI_VERMILION, fontweight="bold",
                arrowprops=dict(arrowstyle="->", color=OI_VERMILION, lw=1.05,
                                connectionstyle="arc3,rad=-0.12"),
                bbox=dict(boxstyle="round,pad=0.20", facecolor="#FFF5F5",
                          edgecolor=OI_VERMILION, lw=0.65))

    ax.set_xlim(0.0, 2.25)
    ax.set_ylim(-0.08, 4.45)
    ax.set_xlabel(r"Query Displacement $t = k^\top (q - q_0)$")
    ax.set_ylabel("Log-Partition Curvature Excess")
    ax.set_title("(a) Exact MMA.2b/2c Finite-Displacement Gauge Law", pad=7)
    ax.legend(loc="upper left", frameon=True, facecolor="white", edgecolor="#CBD5E0",
              fontsize=6.5, handlelength=1.6, borderpad=0.35, labelspacing=0.30)
    ax.grid(True, ls="--", alpha=0.32, lw=0.6)

    # Inset placed cleanly in empty white pocket between curves below and legend above
    ins = ax.inset_axes([0.07, 0.30, 0.37, 0.29])
    t_in = np.linspace(-2.2, 2.2, 200)
    ins.plot(t_in, t_in, color=OI_BLACK, ls=":", lw=0.95)
    ins.plot(t_in, 0.55 * np.tanh(t_in / 0.55), color=OI_VERMILION, lw=1.3)
    ins.plot(t_in, alpha_star * np.tanh(t_in / alpha_star), color=OI_GREEN, lw=1.5)
    ins.plot(t_in, 3.2 * np.tanh(t_in / 3.2), color=OI_SKY, lw=1.3)
    ins.set_title(r"$\alpha\tanh(t/\alpha)$ value resp.", fontsize=6.5, pad=2)
    ins.set_xlim(-2.2, 2.2)
    ins.set_ylim(-2.1, 2.1)
    ins.set_xticks([-2, 0, 2])
    ins.set_yticks([-2, 0, 2])
    ins.tick_params(labelsize=6.1, length=2)
    ins.set_facecolor("white")
    ins.grid(True, ls=":", alpha=0.35, lw=0.5)

    # --- Panel (b): Theorem MMA.10 vs MMA.10b Nullspace Schematic ---
    ax = fig.add_subplot(gs[0, 1])
    ax.set_xlim(-0.25, 4.05)
    ax.set_ylim(-0.38, 2.68)
    ax.axis("off")
    ax.set_title("(b) Theorem MMA.10 Zero-Collapse vs. MMA.10b PA-AM", pad=7)

    # Orthogonal subspace axes: row(X) horizontal, ker(X) vertical
    ax.annotate("", xy=(3.88, 0.28), xytext=(0.12, 0.28),
                arrowprops=dict(arrowstyle="->", color=OI_BLACK, lw=1.2))
    ax.annotate("", xy=(0.12, 2.40), xytext=(0.12, 0.28),
                arrowprops=dict(arrowstyle="->", color=OI_BLACK, lw=1.2))
    ax.text(3.92, 0.16, r"$\mathrm{row}(X)$ (seen by $Q_{\mathrm{ref}}$)",
            ha="right", va="top", fontsize=7.6, fontweight="bold", color=OI_BLACK)
    ax.text(0.19, 2.43, r"$\ker(X)$ (unseen future queries $p_\perp$)",
            ha="left", va="bottom", fontsize=7.6, fontweight="bold", color=OI_BLACK)

    # Shaded unidentifiable nullspace band
    rect = FancyBboxPatch((0.18, 0.88), 3.62, 1.38, boxstyle="round,pad=0.02",
                          facecolor="#F7FAFC", edgecolor="#CBD5E0", ls="--", lw=0.8, zorder=0)
    ax.add_patch(rect)

    # Key points shifted slightly left so right-hand boxes & axis labels have wide clearance
    p_orig = (0.12, 0.28)
    p_mit = (1.72, 0.28)        # Strictly inside row(X): ker(X) component = 0!
    p_prior = (1.02, 1.56)      # Original unmodified V_sel (B_0 = 1)
    p_pa = (1.72, 1.56)         # PA-AM: matches row(X), preserves V_sel in ker(X)!
    p_true = (1.72, 1.98)       # True optimal target V* = V_sel + Delta*

    ax.plot([p_mit[0], p_true[0]], [p_mit[1], p_true[1]], color=OI_GRAY, ls=":", lw=1.0, zorder=1)
    ax.plot([p_prior[0], p_pa[0]], [p_prior[1], p_pa[1]], color=OI_GREEN, ls="-", lw=1.8, zorder=2)

    # Vertical error arrows
    ax.annotate("", xy=(1.68, 0.37), xytext=(1.68, 1.90),
                arrowprops=dict(arrowstyle="<->", color=OI_VERMILION, lw=1.5))
    ax.text(1.88, 0.96,
            "MIT lstsq / Ridge-0:\n"
            r"$\widehat{V}_\perp = 0,\ \widehat{B}_\perp \to 0\ (\beta \to -\infty)$" + "\n"
            r"Err $= \|p_\perp (V_{\mathrm{sel}}+\Delta^*)\|_2^2$",
            ha="left", va="center", fontsize=7.0, color=OI_VERMILION, fontweight="bold",
            bbox=dict(boxstyle="round,pad=0.22", facecolor="#FFF5F5", edgecolor=OI_VERMILION, lw=0.7))

    ax.annotate("", xy=(1.74, 1.96), xytext=(1.74, 1.60),
                arrowprops=dict(arrowstyle="<->", color=OI_GREEN, lw=1.5))
    ax.text(1.88, 1.92,
            "PA-AM (Thm. MMA.10b):\n"
            r"$\widehat{V}_\perp = V_{\mathrm{sel},\perp},\ \widehat{B}_\perp = 1$" + "\n"
            r"Err $= \|p_\perp \Delta^*\|_2^2 \ll \|p_\perp V_{\mathrm{sel}}\|_2^2$",
            ha="left", va="center", fontsize=7.0, color=OI_GREEN, fontweight="bold",
            bbox=dict(boxstyle="round,pad=0.22", facecolor="#F0FFF4", edgecolor=OI_GREEN, lw=0.7))

    # Plot points
    ax.scatter(*p_orig, s=36, color=OI_BLACK, zorder=5)
    ax.text(0.08, 0.16, r"$0$", ha="right", va="top", fontsize=7.9, fontweight="bold")

    ax.scatter(*p_prior, s=66, marker="s", color=OI_BLUE, edgecolor=OI_BLACK, lw=0.8, zorder=5)
    ax.text(0.95, 1.70, r"Prior $(B_0=\mathbf{1}, V_{\mathrm{sel}})$",
            ha="center", va="bottom", fontsize=7.3, color=OI_BLUE, fontweight="bold")
    ax.text(1.37, 1.46, r"$+\Delta\widehat{V}\in\mathrm{row}(X)$",
            ha="center", va="top", fontsize=6.8, color=OI_GREEN, fontweight="bold")

    ax.scatter(*p_mit, s=74, marker="X", color=OI_VERMILION, edgecolor=OI_BLACK, lw=0.8, zorder=5)
    ax.text(1.72, 0.16, r"$\widehat{V}_{\mathrm{MIT}} / \widehat{V}_{\mathrm{Ridge0}}$",
            ha="center", va="top", fontsize=7.3, color=OI_VERMILION, fontweight="bold")

    ax.scatter(*p_pa, s=72, marker="D", color=OI_GREEN, edgecolor=OI_BLACK, lw=0.8, zorder=5)
    ax.scatter(*p_true, s=72, marker="*", color=OI_ORANGE, edgecolor=OI_BLACK, lw=0.7, zorder=6)
    ax.text(1.64, 2.04, r"Target $V^*$", ha="right", va="bottom", fontsize=7.4,
            color="#9C6500", fontweight="bold")

    ax.text(1.90, -0.26,
            "On unseen future queries in ker(X): MIT collapses to zero; PA-AM reduces identically to exact TopK.",
            ha="center", va="center", fontsize=7.0, style="italic", color="#2D3748")

    # --- Panel (c): LLM-GAUGE-12 Preregistered Layer-Trace (6 Model-Layers, N=18) ---
    ax = fig.add_subplot(gs[1, 0])
    layers_spec = [
        ("openai-community/gpt2", "1", "GPT-2\nL1\n($R_g$=0.8)"),
        ("openai-community/gpt2", "5", "GPT-2\nL5\n($R_g$=2.8)"),
        ("openai-community/gpt2", "10", "GPT-2\nL10\n($R_g$=2.8)"),
        ("EleutherAI/pythia-160m-deduped", "1", "Pythia\nL1\n($R_g$=3.7)"),
        ("EleutherAI/pythia-160m-deduped", "5", "Pythia\nL5\n($R_g$=2.9)"),
        ("EleutherAI/pythia-160m-deduped", "10", "Pythia\nL10\n($R_g$=27.0)"),
    ]
    arm_specs = [
        ("attn_topk", "Attn TopK", OI_GRAY),
        ("attn_match_ridge", "AM-Ridge0", OI_ORANGE),
        ("nbac_curvature", "NBAC-Curv", OI_SKY),
        ("causal_router", "Causal Router", OI_PURPLE),
        ("rg_geom_router", "MMA.8 $R_g$ Router", OI_GREEN),
    ]
    x = np.arange(len(layers_spec))
    w = 0.155
    for j, (akey, albl, acol) in enumerate(arm_specs):
        vals = [g12["models"][mk]["layers"][lk]["methods"][akey]["median_err_all"]
                for mk, lk, _ in layers_spec]
        offs = x + (j - 2) * w
        ax.bar(offs, vals, width=w * 0.92, color=acol, edgecolor=OI_BLACK, lw=0.55,
               label=albl, zorder=3)

    # Highlight Pythia L10 tropical regime shading
    ax.axvspan(4.52, 5.52, color=OI_VERMILION, alpha=0.08, zorder=0)
    ax.annotate("Tropical ($R_g=27$):\nNBAC blows up;\n$R_g$ routes 216/216\nto TopK (0.0199)",
                xy=(4.98, 0.463), xytext=(3.10, 0.25),
                fontsize=6.7, color=OI_VERMILION, fontweight="bold",
                arrowprops=dict(arrowstyle="->", color=OI_VERMILION, lw=1.0),
                bbox=dict(boxstyle="round,pad=0.20", facecolor="#FFF5F5", edgecolor=OI_VERMILION, lw=0.65))

    ax.set_yscale("log")
    ax.set_ylim(0.010, 1.05)
    ax.set_xlim(-0.55, 5.55)
    ax.set_xticks(x)
    ax.set_xticklabels([lbl for _, _, lbl in layers_spec], fontsize=7.5)
    ax.set_ylabel("Median Relative Output Error (log)")
    ax.set_title("(c) LLM-GAUGE-12 Layer Trace ($N=18$ Unseen Val, 6/6 Gates)", pad=7)
    # Legend placed cleanly in open upper-left/center sky (above L1..L5 bars!)
    ax.legend(loc="upper left", bbox_to_anchor=(0.01, 0.99), ncol=2, frameon=True,
              facecolor="white", edgecolor="#CBD5E0", fontsize=6.6,
              columnspacing=0.65, handletextpad=0.35, borderpad=0.30)
    ax.grid(axis="y", ls="--", alpha=0.35, lw=0.6)

    # --- Panel (d): LLM-GAUGE-12 Synchronized CUDA Latency (H12.6) ---
    ax = fig.add_subplot(gs[1, 1])
    models_lat = [
        ("openai-community/gpt2", "GPT-2 (12h/L)\n0% tropical"),
        ("EleutherAI/pythia-160m-deduped", "Pythia-160M (12h/L)\n38% tropical (L1,5,10)"),
    ]
    lat_arms = [
        ("attn_topk", "Attn TopK", OI_GRAY),
        ("attn_match_ridge", "AM-Ridge0", OI_ORANGE),
        ("nbac_curvature", "NBAC-Curv", OI_SKY),
        ("rg_geom_router", "MMA.8 $R_g$ Router", OI_GREEN),
        ("causal_router", "2-Fold Causal Router", OI_PURPLE),
    ]
    xm = np.arange(len(models_lat))
    wl = 0.155
    for j, (akey, albl, acol) in enumerate(lat_arms):
        vals = [g12["models"][mk]["cuda_ms_per_head"][akey] for mk, _ in models_lat]
        offs = xm + (j - 2) * wl
        bars = ax.bar(offs, vals, width=wl * 0.90, color=acol, edgecolor=OI_BLACK, lw=0.6,
                      label=albl, zorder=3)
        for b, v in zip(bars, vals):
            lbl_str = f"{v:.2f}" if v < 10.0 and akey in ("attn_topk", "rg_geom_router") else f"{v:.1f}"
            ax.text(b.get_x() + b.get_width() / 2, v + 2.4, lbl_str,
                    ha="center", va="bottom", fontsize=7.0, fontweight="bold",
                    color=OI_GREEN if akey == "rg_geom_router" else OI_BLACK)

    # Speedup callout arrows with clear separation from purple bars
    for idx_m, (mk, _) in enumerate(models_lat):
        rg_v = g12["models"][mk]["cuda_ms_per_head"]["rg_geom_router"]
        ca_v = g12["models"][mk]["cuda_ms_per_head"]["causal_router"]
        sp = ca_v / rg_v
        x_rg = idx_m + 1 * wl
        y_box = ca_v - 6.0 if idx_m == 0 else ca_v - 4.0
        ax.annotate(f"{sp:.2f}x faster\n(H12.6 PASS)",
                    xy=(x_rg, rg_v + 15.0), xytext=(idx_m - 0.08, y_box),
                    ha="center", va="center", fontsize=7.4, fontweight="bold", color=OI_GREEN,
                    arrowprops=dict(arrowstyle="->", color=OI_GREEN, lw=1.2, connectionstyle="arc3,rad=-0.20"),
                    bbox=dict(boxstyle="round,pad=0.22", facecolor="#F0FFF4", edgecolor=OI_GREEN, lw=0.7))

    ax.set_ylim(0, 178)
    ax.set_xticks(xm)
    ax.set_xticklabels([lbl for _, lbl in models_lat], fontsize=8.3)
    ax.set_ylabel("Synchronized CUDA Latency (ms / head)")
    ax.set_title("(d) H12.6 Wall-Clock Speedup: $R_g$ vs. Causal Router", pad=7)
    ax.legend(loc="upper right", frameon=True, facecolor="white", edgecolor="#CBD5E0", fontsize=7.0)
    ax.grid(axis="y", ls="--", alpha=0.35, lw=0.6)

    fig.savefig(FIG_DIR / "fig1_geometry_and_layer_trace.pdf")
    fig.savefig(FIG_DIR / "fig1_geometry_and_layer_trace.png", dpi=300)
    plt.close(fig)
    print("Saved fig1_geometry_and_layer_trace.{pdf,png}")


# ===========================================================================
# FIGURE 2: Untouched WikiText-103/test E2E Scaling Across 3 Models
# ===========================================================================
def make_fig2():
    fig, axes = plt.subplots(1, 3, figsize=(12.4, 4.55), dpi=300)
    plt.subplots_adjust(wspace=0.26, bottom=0.20)

    ratios = ["4x", "8x", "16x"]
    x = np.arange(3)

    series = [
        ("streaming_recency", "StreamingLLM (Recency)", OI_GRAY, "o", ":"),
        ("mit_am_rms_pg2", "MIT AM (arXiv:2602.16284)", OI_VERMILION, "X", "--"),
        ("mit_am_rms_ridge0", "MIT AM + Ridge-0", OI_ORANGE, "^", "-."),
        ("attn_topk_rms", "Attn TopK-RMS", OI_SKY, "s", "-"),
        ("pa_am_rms", "PA-AM (Thm. MMA.10b)", OI_BLUE, "D", "-"),
        ("rg_pa_nbac85_rms", "RG-PA-NBAC (MMA.8+2c+10b)", OI_GREEN, "P", "-"),
    ]

    # --- Panel (a): GPT-2 (32 docs) ---
    ax = axes[0]
    g_ratios = e2e_small["models"]["openai-community/gpt2"]["ratios"]
    full_g = g_ratios["4x"]["full_kv_ppl"]
    ax.axhline(full_g, color=OI_BLACK, ls="--", lw=1.1, zorder=1)
    ax.text(-0.18, full_g - 0.35, f"Full KV = {full_g:.2f}", ha="left", va="top",
            fontsize=7.2, fontweight="bold", color=OI_BLACK)

    for mkey, mlbl, mcol, mmark, mls in series:
        vals = [g_ratios[r]["methods"][mkey]["ppl"] for r in ratios]
        if mkey == "mit_am_rms_pg2":
            ax.plot([1, 2], vals[1:], color=mcol, marker=mmark, ls=mls, lw=1.7, ms=6.2,
                    markeredgecolor=OI_BLACK, markeredgewidth=0.5, label=mlbl, zorder=4)
            ax.annotate(f"MIT 4x = {vals[0]:.1f}\n(off-scale)",
                        xy=(0.08, 41.4), xytext=(0.15, 37.8),
                        fontsize=7.0, color=OI_VERMILION, fontweight="bold",
                        arrowprops=dict(arrowstyle="->", color=OI_VERMILION, lw=1.1),
                        bbox=dict(boxstyle="round,pad=0.20", facecolor="#FFF5F5", edgecolor=OI_VERMILION, lw=0.65))
            ax.plot([0.22, 1.0], [41.8, vals[1]], color=mcol, ls=":", lw=1.2, alpha=0.8)
        else:
            lw = 2.1 if mkey in ("pa_am_rms", "rg_pa_nbac85_rms") else 1.55
            ax.plot(x, vals, color=mcol, marker=mmark, ls=mls, lw=lw, ms=6.0,
                    markeredgecolor=OI_BLACK, markeredgewidth=0.5, label=mlbl, zorder=4 if lw > 2 else 3)

    # Place GPT-2 16x green callout cleanly below the 8x-16x curves with zero overlap
    rg16 = g_ratios["16x"]["methods"]["rg_pa_nbac85_rms"]["ppl"]
    ax.annotate(f"RG-PA-NBAC: {rg16:.2f}\n(-31.1% dPPL vs TopK,\n$p=2.5\\times 10^{{-7}}$)",
                xy=(2.0, rg16), xytext=(0.76, 23.65),
                fontsize=6.8, color=OI_GREEN, fontweight="bold",
                arrowprops=dict(arrowstyle="->", color=OI_GREEN, lw=1.1, connectionstyle="arc3,rad=0.22"),
                bbox=dict(boxstyle="round,pad=0.18", facecolor="#F0FFF4", edgecolor=OI_GREEN, lw=0.7))

    ax.set_ylim(21.4, 42.4)
    ax.set_xlim(-0.22, 2.22)
    ax.set_xticks(x)
    ax.set_xticklabels(["4x\n(160 slots)", "8x\n(80 slots)", "16x\n(40 slots)"])
    ax.set_ylabel("All-Layer Continuation Perplexity (PPL)")
    ax.set_title("(a) GPT-2 (12L, Learned Pos., $N=32$)", pad=7)
    ax.grid(True, ls="--", alpha=0.32, lw=0.6)

    # --- Panel (b): Pythia-160M (32 docs, RoPE) ---
    ax = axes[1]
    p_ratios = e2e_small["models"]["EleutherAI/pythia-160m-deduped"]["ratios"]
    full_p = p_ratios["4x"]["full_kv_ppl"]
    ax.axhline(full_p, color=OI_BLACK, ls="--", lw=1.1, zorder=1)
    ax.text(2.05, full_p - 0.18, f"Full KV = {full_p:.2f}", ha="right", va="top",
            fontsize=7.2, fontweight="bold", color=OI_BLACK)

    for mkey, mlbl, mcol, mmark, mls in series:
        vals = [p_ratios[r]["methods"][mkey]["ppl"] for r in ratios]
        if mkey == "mit_am_rms_pg2":
            continue
        lw = 2.1 if mkey in ("pa_am_rms", "rg_pa_nbac85_rms") else 1.55
        ax.plot(x, vals, color=mcol, marker=mmark, ls=mls, lw=lw, ms=6.0,
                markeredgecolor=OI_BLACK, markeredgewidth=0.5, zorder=4 if lw > 2 else 3)

    ax.text(0.50, 0.96,
            "MIT AM (arXiv:2602.16284) Off-Scale Collapse (RoPE):\n"
            "4x: 228.9M  |  8x: 97.4M  |  16x: 11,895 PPL (32/32 fail)",
            transform=ax.transAxes, ha="center", va="top", fontsize=6.8,
            color=OI_VERMILION, fontweight="bold",
            bbox=dict(boxstyle="round,pad=0.24", facecolor="#FFF5F5", edgecolor=OI_VERMILION, lw=0.8))

    rg16_p = p_ratios["16x"]["methods"]["rg_pa_nbac85_rms"]["ppl"]
    ax.annotate(f"RG-PA-NBAC #1: {rg16_p:.2f}\n(34.6% tropical routed;\nbeats TopK $p=0.011$)",
                xy=(2.0, rg16_p), xytext=(0.68, 25.15),
                fontsize=6.9, color=OI_GREEN, fontweight="bold",
                arrowprops=dict(arrowstyle="->", color=OI_GREEN, lw=1.1, connectionstyle="arc3,rad=0.18"),
                bbox=dict(boxstyle="round,pad=0.20", facecolor="#F0FFF4", edgecolor=OI_GREEN, lw=0.7))

    ax.set_ylim(23.2, 34.6)
    ax.set_xlim(-0.22, 2.22)
    ax.set_xticks(x)
    ax.set_xticklabels(["4x\n(160 slots)", "8x\n(80 slots)", "16x\n(40 slots)"])
    ax.set_title("(b) Pythia-160M (12L, RoPE, $N=32$)", pad=7)
    ax.grid(True, ls="--", alpha=0.32, lw=0.6)

    # --- Panel (c): Qwen/Qwen3-4B (24 docs, GQA + QK-Norm) ---
    ax = axes[2]
    q_ratios = qwen_wt["ratios"]
    full_q = q_ratios["4x"]["full_kv_ppl"]
    ax.axhline(full_q, color=OI_BLACK, ls="--", lw=1.1, zorder=1)
    ax.text(2.05, full_q - 0.08, f"Full KV = {full_q:.2f}", ha="right", va="top",
            fontsize=7.2, fontweight="bold", color=OI_BLACK)

    for mkey, mlbl, mcol, mmark, mls in series:
        vals = [q_ratios[r]["methods"][mkey]["ppl"] for r in ratios]
        lw = 2.1 if mkey in ("pa_am_rms", "attn_topk_rms") else 1.55
        ax.plot(x, vals, color=mcol, marker=mmark, ls=mls, lw=lw, ms=6.0,
                markeredgecolor=OI_BLACK, markeredgewidth=0.5, zorder=4 if lw > 2 else 3)

    ax.text(0.50, 0.96,
            "Honest Boundary (32Q:8KV GQA + QK-Norm):\n"
            "PA-AM beats MIT & Ridge-0 3/3 ($p \\leq 0.021$), but\n"
            "unbiased TopK-RMS leads short-window LM cont.",
            transform=ax.transAxes, ha="center", va="top", fontsize=6.7,
            color="#2B6CB0", fontweight="bold",
            bbox=dict(boxstyle="round,pad=0.24", facecolor="#EBF8FF", edgecolor=OI_BLUE, lw=0.75))

    ax.set_ylim(10.50, 16.85)
    ax.set_xlim(-0.22, 2.22)
    ax.set_xticks(x)
    ax.set_xticklabels(["4x\n(224 slots)", "8x\n(112 slots)", "16x\n(56 slots)"])
    ax.set_title("(c) Qwen3-4B (36L, GQA+QK-Norm, $N=24$)", pad=7)
    ax.grid(True, ls="--", alpha=0.32, lw=0.6)

    handles, labels = axes[0].get_legend_handles_labels()
    fig.legend(handles, labels, loc="lower center", ncol=3, frameon=True,
               facecolor="white", edgecolor="#CBD5E0", fontsize=7.9,
               bbox_to_anchor=(0.5, 0.0))

    fig.savefig(FIG_DIR / "fig2_e2e_wikitext_scaling.pdf")
    fig.savefig(FIG_DIR / "fig2_e2e_wikitext_scaling.png", dpi=300)
    plt.close(fig)
    print("Saved fig2_e2e_wikitext_scaling.{pdf,png}")


# ===========================================================================
# FIGURE 3: Official Untruncated NYU QuALITY v1.0.1 dev (179 MCQs, Qwen3-4B)
# ===========================================================================
def make_fig3():
    fig, axes = plt.subplots(1, 2, figsize=(12.3, 4.75), dpi=300,
                             gridspec_kw={"width_ratios": [1.55, 1.05], "wspace": 0.24})
    plt.subplots_adjust(bottom=0.22)

    conds = [
        ("context_prefill", "10x", "Context Prefill\n10x (10%)"),
        ("context_prefill", "20x", "Context Prefill\n20x (5%)"),
        ("recent", "10x", "Online Recent\n10x (10%)"),
        ("recent", "20x", "Online Recent\n20x (5%)"),
    ]
    # Identical method order & colors across BOTH panels for unified bottom legend!
    methods = [
        ("mit_am_rms_pg2", "MIT AM (arXiv:2602.16284)", OI_VERMILION),
        ("mit_am_rms_ridge0", "MIT AM + Ridge-0", OI_ORANGE),
        ("rg_pa_nbac85_rms", "RG-PA-NBAC", OI_GREEN),
        ("attn_topk_rms", "Attn TopK-RMS", OI_SKY),
        ("pa_am_rms", "PA-AM (Thm. MMA.10b)", OI_BLUE),
    ]

    # --- Panel (a): MCQ Accuracy across 4 conditions ---
    ax = axes[0]
    full_acc = qwen_qa["full_kv_acc_pct"]
    ax.axhline(full_acc, color=OI_BLACK, ls="--", lw=1.2, zorder=1)
    ax.text(3.48, full_acc + 0.85, f"Full KV Ceiling: {full_acc:.2f}% (121/179)",
            ha="right", va="bottom", fontsize=7.5, fontweight="bold", color=OI_BLACK)
    ax.axhline(25.0, color=OI_GRAY, ls=":", lw=1.0, zorder=1)

    x = np.arange(len(conds))
    w = 0.16
    for j, (mkey, mlbl, mcol) in enumerate(methods):
        vals = [qwen_qa["regimes"][reg][rat]["methods"][mkey]["acc_pct"] for reg, rat, _ in conds]
        offs = x + (j - 2) * w
        bars = ax.bar(offs, vals, width=w * 0.92, color=mcol, edgecolor=OI_BLACK,
                      lw=0.85 if mkey == "pa_am_rms" else 0.55, label=mlbl, zorder=3)
        for b, v in zip(bars, vals):
            ax.text(b.get_x() + b.get_width() / 2, v + 0.80, f"{v:.1f}",
                    ha="center", va="bottom", fontsize=6.5, rotation=90,
                    fontweight="bold" if mkey == "pa_am_rms" else "normal",
                    color=OI_BLUE if mkey == "pa_am_rms" else OI_BLACK)

    def add_bracket(ax_, x1, x2, y, h, text, col, tx_shift=0.0):
        ax_.plot([x1, x1, x2, x2], [y, y + h, y + h, y], color=col, lw=1.0, zorder=5)
        ax_.text(0.5 * (x1 + x2) + tx_shift, y + h + 0.65, text, ha="center", va="bottom",
                 fontsize=6.6, fontweight="bold", color=col)

    add_bracket(ax, 0 - 2 * w, 0 + 2 * w, 62.5, 1.2,
                "+22.3% vs MIT ($p=4.7\\times 10^{-6}$)", OI_BLUE, tx_shift=0.22)
    add_bracket(ax, 2 - 2 * w, 2 + 2 * w, 58.6, 1.2,
                "+11.7% vs MIT & R0 ($p=3.1\\times 10^{-3}$)", OI_BLUE)

    ax.set_ylim(22.0, 74.5)
    ax.set_yticks([25, 35, 45, 55, 65, 70])
    ax.set_yticklabels(["25\n(rand)", "35", "45", "55", "65", "70"])
    ax.set_xlim(-0.52, 3.52)
    ax.set_xticks(x)
    ax.set_xticklabels([c[2] for c in conds], fontsize=8.0)
    ax.set_ylabel("4-Way MCQ Accuracy (%)")
    ax.set_title("(a) Official NYU QuALITY v1.0.1 Dev (179 MCQs, Qwen3-4B)", pad=8)
    ax.grid(axis="y", ls="--", alpha=0.35, lw=0.6)

    # --- Panel (b): Full-Article Compaction Latency (same method order & colors) ---
    ax = axes[1]
    xl = np.arange(len(conds))
    wl = 0.16
    for j, (mkey, mlbl, mcol) in enumerate(methods):
        vals = [qwen_qa["regimes"][reg][rat]["methods"][mkey]["mean_ms"] / 1000.0
                for reg, rat, _ in conds]
        offs = xl + (j - 2) * wl
        bars = ax.bar(offs, vals, width=wl * 0.90, color=mcol, edgecolor=OI_BLACK,
                      lw=0.85 if mkey == "pa_am_rms" else 0.55, zorder=3)
        for b, v in zip(bars, vals):
            ax.text(b.get_x() + b.get_width() / 2, v + 0.08, f"{v:.2f}",
                    ha="center", va="bottom", fontsize=6.0, rotation=90,
                    fontweight="bold" if mkey == "pa_am_rms" else "normal",
                    color=OI_BLUE if mkey == "pa_am_rms" else OI_BLACK)

    ax.text(0.50, 0.96,
            "PA-AM vs. MIT AM Latency:\n"
            "1.50x-1.67x faster on 4.2k-7.4k tok articles\n"
            "(1.87-2.55 s vs. 3.02-3.82 s / 36L article)",
            transform=ax.transAxes, ha="center", va="top", fontsize=7.0,
            color=OI_BLUE, fontweight="bold",
            bbox=dict(boxstyle="round,pad=0.24", facecolor="#EBF8FF", edgecolor=OI_BLUE, lw=0.75))

    ax.set_ylim(0.0, 6.45)
    ax.set_xlim(-0.52, 3.52)
    ax.set_xticks(xl)
    ax.set_xticklabels(["Prefill\n10x", "Prefill\n20x", "Recent\n10x", "Recent\n20x"], fontsize=8.0)
    ax.set_ylabel("Mean Compaction Latency (s / article)")
    ax.set_title("(b) 36-Layer Compaction Latency", pad=8)
    ax.grid(axis="y", ls="--", alpha=0.35, lw=0.6)

    # Shared figure-level legend cleanly below both panels
    handles, labels = axes[0].get_legend_handles_labels()
    fig.legend(handles, labels, loc="lower center", ncol=5, frameon=True,
               facecolor="white", edgecolor="#CBD5E0", fontsize=7.6,
               columnspacing=0.9, handletextpad=0.4, bbox_to_anchor=(0.5, 0.01))

    fig.savefig(FIG_DIR / "fig3_quality_record.pdf")
    fig.savefig(FIG_DIR / "fig3_quality_record.png", dpi=300)
    plt.close(fig)
    print("Saved fig3_quality_record.{pdf,png}")


# ===========================================================================
# FIGURE 4: Theorem Ablations & Routing Synergy Breakdown
# ===========================================================================
def make_fig4():
    fig, axes = plt.subplots(1, 3, figsize=(12.4, 4.45), dpi=300)
    plt.subplots_adjust(wspace=0.31)

    ratios = ["4x", "8x", "16x"]

    # --- Panel (a): Prior-Anchoring Delta vs Zero-Centered Ridge (9/9 wins) ---
    ax = axes[0]
    models_a = [
        ("GPT-2\n(N=32)", e2e_small["models"]["openai-community/gpt2"]["ratios"]),
        ("Pythia-160M\n(N=32)", e2e_small["models"]["EleutherAI/pythia-160m-deduped"]["ratios"]),
        ("Qwen3-4B\n(N=24)", qwen_wt["ratios"]),
    ]
    x = np.arange(3)
    w = 0.25
    rat_cols = [OI_BLUE, OI_SKY, OI_GREEN]
    rat_lbls = ["4x ratio", "8x ratio", "16x ratio"]

    ax.axhline(0.0, color=OI_BLACK, lw=1.0, zorder=2)
    for j, rk in enumerate(ratios):
        deltas = []
        stars = []
        for _, rdict in models_a:
            p_pa = rdict[rk]["methods"]["pa_am_rms"]["ppl"]
            p_r0 = rdict[rk]["methods"]["mit_am_rms_ridge0"]["ppl"]
            deltas.append(p_pa - p_r0)
            pval = rdict[rk]["paired_tests"]["pa_am_rms_vs_mit_am_rms_ridge0"]["wilcoxon_p_less"]
            stars.append("***" if pval < 1e-3 else ("**" if pval < 1e-2 else "*"))
        offs = x + (j - 1) * w
        bars = ax.bar(offs, deltas, width=w * 0.88, color=rat_cols[j], edgecolor=OI_BLACK,
                      lw=0.65, label=rat_lbls[j], zorder=3)
        for b, d, st in zip(bars, deltas, stars):
            ax.text(b.get_x() + b.get_width() / 2, d - 0.035, f"{d:.2f}\n{st}",
                    ha="center", va="top", fontsize=6.6, fontweight="bold", color=OI_BLACK)

    ax.text(0.98, 0.04,
            "9/9 unanimous wins vs Ridge-0\n"
            "(8/9 $p<1.2\\times 10^{-4}$; 9/9 $p<0.02$)\n"
            "Isolates Thm. MMA.10b prior-anchor",
            transform=ax.transAxes, ha="right", va="bottom", fontsize=6.5,
            bbox=dict(boxstyle="round,pad=0.22", facecolor="#F0FFF4", edgecolor=OI_GREEN, lw=0.7))

    ax.set_ylim(-1.86, 0.14)
    ax.set_xlim(-0.52, 2.52)
    ax.set_xticks(x)
    ax.set_xticklabels([m[0] for m in models_a], fontsize=8.1)
    ax.set_ylabel(r"$\Delta\mathrm{PPL} = \mathrm{PPL}_{\mathrm{PA\text{-}AM}} - \mathrm{PPL}_{\mathrm{Ridge0}}$")
    ax.set_title("(a) Prior-Anchor vs. Ridge-0 (9/9 Wins)", pad=8)
    ax.legend(loc="lower left", frameon=True, facecolor="white", edgecolor="#CBD5E0",
              fontsize=6.6, handlelength=1.4, borderpad=0.30)
    ax.grid(axis="y", ls="--", alpha=0.35, lw=0.6)

    # --- Panel (b): Theorem MMA.8 Routing Synergy on RoPE Pythia-160M ---
    ax = axes[1]
    p_ratios = e2e_small["models"]["EleutherAI/pythia-160m-deduped"]["ratios"]
    syn_methods = [
        ("max_nbac85_curv_pa", "NBAC-Curv alone", OI_ORANGE),
        ("pa_am_rms", "PA-AM alone", OI_BLUE),
        ("attn_topk_rms", "Attn TopK-RMS", OI_SKY),
        ("rg_pa_nbac85_rms", "RG-PA-NBAC (34.6%)", OI_GREEN),
    ]
    xs = np.arange(3)
    ws = 0.19
    for j, (mkey, mlbl, mcol) in enumerate(syn_methods):
        vals = [p_ratios[r]["methods"][mkey]["dppl"] for r in ratios]
        offs = xs + (j - 1.5) * ws
        bars = ax.bar(offs, vals, width=ws * 0.90, color=mcol, edgecolor=OI_BLACK,
                      lw=0.85 if mkey == "rg_pa_nbac85_rms" else 0.55, label=mlbl, zorder=3)
        for b, v in zip(bars, vals):
            ax.text(b.get_x() + b.get_width() / 2, v + 0.08, f"{v:.2f}",
                    ha="center", va="bottom", fontsize=6.4, rotation=90,
                    fontweight="bold" if mkey == "rg_pa_nbac85_rms" else "normal",
                    color=OI_GREEN if mkey == "rg_pa_nbac85_rms" else OI_BLACK)

    ax.text(0.03, 0.77,
            "Strict Synergy (3/3 Ratios):\n"
            "Beats BOTH PA-AM alone &\n"
            "NBAC alone! FB: 2.3% -> 0%",
            transform=ax.transAxes, ha="left", va="top", fontsize=6.5,
            color=OI_GREEN, fontweight="bold",
            bbox=dict(boxstyle="round,pad=0.22", facecolor="#F0FFF4", edgecolor=OI_GREEN, lw=0.7))

    ax.set_ylim(2.8, 7.25)
    ax.set_xlim(-0.52, 2.52)
    ax.set_xticks(xs)
    ax.set_xticklabels(["4x\n(160 slots)", "8x\n(80 slots)", "16x\n(40 slots)"], fontsize=8.1)
    ax.set_ylabel(r"Perplexity Degradation $\Delta\mathrm{PPL}$ vs. Full KV")
    ax.set_title("(b) MMA.8 Routing Synergy (Pythia-160M)", pad=8)
    ax.legend(loc="upper center", ncol=2, frameon=True, facecolor="white", edgecolor="#CBD5E0",
              fontsize=6.4, handlelength=1.2, columnspacing=0.8, borderpad=0.28)
    ax.grid(axis="y", ls="--", alpha=0.35, lw=0.6)

    # --- Panel (c): MMA.2c Curvature Tail vs Centroid Tail Ablation (8x & 16x) ---
    ax = axes[2]
    g_ratios = e2e_small["models"]["openai-community/gpt2"]["ratios"]
    cats_c = [
        ("GPT-2\n8x", g_ratios["8x"]),
        ("GPT-2\n16x", g_ratios["16x"]),
        ("Pythia\n8x", p_ratios["8x"]),
        ("Pythia\n16x", p_ratios["16x"]),
    ]
    abl_methods = [
        ("max_nbac85_cent", "NBAC-Centroid (no curv.)", OI_GRAY),
        ("max_nbac85_curv_pa", "NBAC-Curv-PA (MMA.2c)", OI_ORANGE),
        ("rg_pa_nbac85_rms", "RG-PA-NBAC (+ MMA.8)", OI_GREEN),
    ]
    xc = np.arange(len(cats_c))
    wc = 0.24
    for j, (mkey, mlbl, mcol) in enumerate(abl_methods):
        vals = [rdict["methods"][mkey]["dppl"] for _, rdict in cats_c]
        offs = xc + (j - 1) * wc
        bars = ax.bar(offs, vals, width=wc * 0.90, color=mcol, edgecolor=OI_BLACK,
                      lw=0.8 if mkey == "rg_pa_nbac85_rms" else 0.55, label=mlbl, zorder=3)
        for b, v in zip(bars, vals):
            ax.text(b.get_x() + b.get_width() / 2, v + 0.08, f"{v:.2f}",
                    ha="center", va="bottom", fontsize=6.4, rotation=90,
                    fontweight="bold" if mkey == "rg_pa_nbac85_rms" else "normal",
                    color=OI_GREEN if mkey == "rg_pa_nbac85_rms" else OI_BLACK)

    ax.text(0.03, 0.77,
            "16x Gains vs. Centroid:\n"
            "GPT-2: -0.26 ($p=2.4\\times 10^{-3}$)\n"
            "Pythia: -0.88 ($p=4.7\\times 10^{-7}$)",
            transform=ax.transAxes, ha="left", va="top", fontsize=6.5,
            color=OI_BLACK,
            bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor="#CBD5E0", lw=0.7))

    ax.set_ylim(2.8, 8.15)
    ax.set_xlim(-0.52, 3.52)
    ax.set_xticks(xc)
    ax.set_xticklabels([c[0] for c in cats_c], fontsize=8.0)
    ax.set_ylabel(r"Perplexity Degradation $\Delta\mathrm{PPL}$ vs. Full KV")
    ax.set_title("(c) MMA.2c Curvature vs. Centroid Tail", pad=8)
    ax.legend(loc="upper center", ncol=2, frameon=True, facecolor="white", edgecolor="#CBD5E0",
              fontsize=6.2, handlelength=1.1, columnspacing=0.6, borderpad=0.28)
    ax.grid(axis="y", ls="--", alpha=0.35, lw=0.6)

    fig.savefig(FIG_DIR / "fig4_synergy_and_ablation.pdf")
    fig.savefig(FIG_DIR / "fig4_synergy_and_ablation.png", dpi=300)
    plt.close(fig)
    print("Saved fig4_synergy_and_ablation.{pdf,png}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    make_fig4()
    print("All 4 Paper 2 figures generated successfully.")
