#!/usr/bin/env python3
"""
Generate 2 crisp, publication-grade PNG figures (<= 150 KB each) directly from
verified certificate outputs and reference data in this repository.
"""

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle
import mpmath as mp
import numpy as np
from PIL import Image

REPO_ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = REPO_ROOT / "figures"
FIG_DIR.mkdir(exist_ok=True)

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 7.8,
    "figure.dpi": 165,
    "savefig.dpi": 165,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def load_json(rel_path: str):
    return json.loads((REPO_ROOT / rel_path).read_text(encoding="utf-8"))


def parse_arb_num(s) -> float:
    if isinstance(s, (int, float)):
        return float(s)
    s = str(s).strip()
    if s.startswith("["):
        s = s[1:].split("+/-")[0].strip()
    return float(s)


def save_compact_png(fig, out_path: Path, max_colors: int = 192):
    tmp_path = out_path.with_suffix(".tmp.png")
    fig.savefig(tmp_path, bbox_inches="tight", pad_inches=0.12)
    plt.close(fig)
    im = Image.open(tmp_path).convert("RGB")
    q = im.quantize(colors=max_colors, method=Image.Quantize.MEDIANCUT, dither=Image.Dither.NONE)
    q.save(out_path, format="PNG", optimize=True, compress_level=9)
    tmp_path.unlink()
    size = out_path.stat().st_size
    print(f"Saved {out_path.relative_to(REPO_ROOT)} ({size} bytes)")
    if size > 150 * 1024:
        raise RuntimeError(f"Figure {out_path.name} exceeds 150 KB: {size} bytes")


def eval_rat_str_poly(r_arr, str_list):
    mp.mp.dps = 55
    coeffs = []
    for s in str_list:
        if "/" in s:
            p, q = s.split("/")
            coeffs.append(mp.mpf(int(p)) / mp.mpf(int(q)))
        else:
            coeffs.append(mp.mpf(int(s)))
    out = np.zeros(len(r_arr), dtype=np.float64)
    for idx, rv in enumerate(r_arr):
        rm = mp.mpf(float(rv))
        acc = mp.mpf(0)
        for c in reversed(coeffs):
            acc = acc * rm + c
        out[idx] = float(acc)
    return out


def make_fig1():
    b0 = load_json("certs/reference_data/branch0_numerical.json")
    b1 = load_json("certs/reference_data/branch1_numerical.json")
    summary = load_json("certs/reference_data/verified_summary.json")

    def extract_branch(bdata):
        betas, growth = [], []
        for row in bdata["steps"]:
            bt, c_im = float(row[0]), float(row[2])
            if c_im >= -5e-4:
                betas.append(bt)
                growth.append(max(2.0 * c_im, 0.0))
        return np.array(betas), np.array(growth)

    beta0, gr0 = extract_branch(b0)
    beta1, gr1 = extract_branch(b1)

    beta_map = {
        "m2_b000": 0.0, "m2_b005": 0.05, "m2_b010": 0.10, "m2_b015": 0.15,
        "m2_b020": 0.20, "m2_b025": 0.25, "m2_b030": 0.30, "m2_b035": 0.35,
        "m2_b040": 0.40, "m2_b0414": 0.414,
    }
    distinct_plane_order = [
        "m2_b000", "m2_b005", "m2_b010", "m2_b015", "m2_b020",
        "m2_b025", "m2_b030", "m2_b035", "m2_b040", "m2_b0414",
        "m2_rev010", "m3_k10_b010",
    ]

    std_betas, std_gr = [], []
    all_labels, all_kappas, all_radii, all_colors = [], [], [], []

    for name in distinct_plane_order:
        bnds = summary["plane"][name]["bounds"]
        kap = parse_arb_num(bnds["kappa"])
        rc = parse_arb_num(bnds["r_c"])
        m_val = 3 if name.startswith("m3_") else 2
        rlam = m_val * rc
        gr = parse_arb_num(bnds["Re_lambda_lower"])
        if name in beta_map:
            std_betas.append(beta_map[name])
            std_gr.append(gr)
        all_labels.append(name)
        all_kappas.append(kap)
        all_radii.append(rlam)
        all_colors.append("#1f77b4" if name in beta_map else ("#2ca02c" if "rev" in name else "#9467bd"))

    for name in ["shear_stressfree", "shear_noslip", "tear_stressfree", "tear_noslip"]:
        bnds = summary["disk"][name]["bounds"]
        kap = parse_arb_num(bnds["kappa"])
        rad = parse_arb_num(bnds["lambda_radius"])
        short_name = "disk_" + name.replace("stressfree", "sf").replace("noslip", "ns")
        all_labels.append(short_name)
        all_kappas.append(kap)
        all_radii.append(rad)
        all_colors.append("#d62728" if "tear" in name else "#ff7f0e")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.7), gridspec_kw={"width_ratios": [1.0, 1.18]})

    # Panel A
    ax1.plot(beta0, gr0, color="#1f77b4", lw=2.0, label="Mode 1 numerical branch (m = 2)")
    ax1.plot(beta1, gr1, color="#7f7f7f", lw=1.6, ls="--", label="Mode 2 numerical branch (m = 2)")
    ax1.scatter(std_betas, std_gr, s=48, marker="D", color="#d62728", edgecolor="black", lw=0.65, zorder=5,
                label="Certified Arb CAP (10 sampled beta values)")
    ax1.axvline(0.42731950, color="#7f7f7f", ls=":", lw=1.2)
    ax1.axvline(0.58156855, color="#1f77b4", ls=":", lw=1.2)
    ax1.annotate("Mode 2 neutral (num.)\n" + r"$\beta \approx 0.4273$", xy=(0.4273, 0.008), xytext=(0.04, 0.032),
                 arrowprops=dict(arrowstyle="->", color="#555555", lw=0.9), fontsize=7.8, color="#333333",
                 bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#dddddd", alpha=0.92))
    ax1.annotate("Mode 1 neutral (num.)\n" + r"$\beta \approx 0.5816$", xy=(0.5816, 0.008), xytext=(0.445, 0.165),
                 arrowprops=dict(arrowstyle="->", color="#1f77b4", lw=0.9), fontsize=7.8, color="#1f77b4",
                 bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#cfe2f3", alpha=0.92))
    ax1.annotate("Highest certified point\n" + r"$\beta = 0.414\ (r_c = 6\times 10^{-8})$", xy=(0.414, 0.1552), xytext=(0.03, 0.105),
                 arrowprops=dict(arrowstyle="->", color="#d62728", lw=0.9), fontsize=7.8, color="#b22222",
                 bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#f4cccc", alpha=0.94))
    ax1.set_xlim(-0.02, 0.62)
    ax1.set_ylim(-0.005, 0.345)
    ax1.set_xlabel(r"Alfven-to-shear magnetic ratio $\beta$")
    ax1.set_ylabel(r"Linear growth rate $\mathrm{Re}(\lambda)$")
    ax1.set_title(r"A. Howard-Gupta Stabilization (10 Sampled $\beta$ Values, $m = 2$)")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95)

    # Panel B
    x_idx = np.arange(len(all_labels))
    ax2.bar(x_idx, all_kappas, color=all_colors, alpha=0.86, edgecolor="black", lw=0.45, width=0.68,
            label="Contraction factor kappa (bars)")
    ax2.axhline(1.0, color="black", ls="--", lw=1.1, label="Contraction barrier kappa = 1")
    ax2.set_ylim(0, 1.32)
    ax2.set_xticks(x_idx)
    ax2.set_xticklabels(all_labels, rotation=42, ha="right", fontsize=7.8)
    ax2.set_ylabel(r"Certified contraction factor $\kappa < 1$")
    ax2.set_title(r"B. 12 Distinct Whole-Plane + 4 Disk CAPs: $\kappa$ & Radius")

    ax2_r = ax2.twinx()
    ax2_r.spines["top"].set_visible(False)
    ax2_r.plot(x_idx, np.log10(all_radii), color="#111111", marker="o", ms=4.3, lw=1.4, ls="-",
               label=r"$\log_{10}$(certified eigenvalue radius)")
    ax2_r.set_ylabel(r"$\log_{10}$(certified eigenvalue radius)")
    ax2_r.set_ylim(-44, 6)
    ax2_r.grid(False)

    h1, l1 = ax2.get_legend_handles_labels()
    h2, l2 = ax2_r.get_legend_handles_labels()
    ax2.legend(h1 + h2, l1 + l2, loc="upper left", frameon=True, framealpha=0.95, fontsize=7.6)

    fig.suptitle("2D Incompressible MHD Spectral Instability: Whole-Plane & Finite-Dissipation Disk CAP Summary",
                 fontsize=11.4, fontweight="bold", y=0.98)
    plt.tight_layout(rect=[0, 0, 1, 0.93])
    save_compact_png(fig, FIG_DIR / "fig1_howard_gupta_and_cap_summary.png")


def make_fig2():
    exact_disk = load_json("certs/reference_data/disk_exact_polynomials.json")
    tsf = exact_disk["tear_stressfree"]
    tns = exact_disk["tear_noslip"]

    fig, axes = plt.subplots(1, 3, figsize=(13.0, 4.35))

    # Panel A: Theorem 3a certified resistive tearing region nu*eta <= 4e-5
    ax = axes[0]
    nu_vals = np.logspace(-5.5, -0.8, 220)
    eta_curve = 4e-5 / nu_vals
    ax.fill_between(nu_vals, 1e-6, np.minimum(eta_curve, 1e0), color="#2ca02c", alpha=0.22,
                    label="Certified unstable: nu*eta <= 4e-5")
    ax.plot(nu_vals, eta_curve, color="#2ca02c", lw=2.0, label="Boundary nu*eta = 4e-5 (Thm 3a)")

    pts = [
        (3e-3, 3e-3, "lambda* > 0.08847", (4.5e-3, 2.2e-2)),
        (1e-3, 1e-3, "lambda* > 0.09173", (2.6e-3, 1.8e-4)),
        (1e-4, 1e-4, "lambda* > 0.02412", (2.8e-4, 2.4e-5)),
        (1e-5, 1e-3, "lambda* > 0.14398", (1.2e-5, 1.6e-2)),
    ]
    for nv, ev, txt, xytext in pts:
        ax.scatter([nv], [ev], color="#d62728", s=48, edgecolor="black", lw=0.65, zorder=5)
        ax.annotate(txt, xy=(nv, ev), xytext=xytext,
                    arrowprops=dict(arrowstyle="->", color="#444444", lw=0.85), fontsize=7.5)

    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(4e-6, 1.2e-1)
    ax.set_ylim(4e-6, 1.2e-1)
    ax.set_xlabel("Viscosity nu")
    ax.set_ylabel("Resistivity eta")
    ax.set_title("A. Thm 3a Tearing Region (b = J_1(7r) e_theta, m = 2)")
    ax.legend(loc="lower left", frameon=True, framealpha=0.95, fontsize=7.4)

    # Panel B: Theorem 3b certified tearing radial profiles + normalized linear flux amplitude at r_s
    ax = axes[1]
    r_grid = np.linspace(0.0, 1.0, 120)
    rs = math.sqrt(2.0 / 7.0)
    B_bg = (1.0 - 3.5 * r_grid**2) * (1.0 - r_grid**2) ** 2

    a_sf = eval_rat_str_poly(r_grid, tsf["a_r_monomials_re_im"][0])
    phi_sf = eval_rat_str_poly(r_grid, tsf["phi_r_monomials_re_im"][1])
    a_ns = eval_rat_str_poly(r_grid, tns["a_r_monomials_re_im"][0])

    sgn_sf = 1.0 if eval_rat_str_poly(np.array([rs]), tsf["a_r_monomials_re_im"][0])[0] >= 0 else -1.0
    sgn_ns = 1.0 if eval_rat_str_poly(np.array([rs]), tns["a_r_monomials_re_im"][0])[0] >= 0 else -1.0
    a_sf_n = sgn_sf * a_sf / np.max(np.abs(a_sf))
    a_ns_n = sgn_ns * a_ns / np.max(np.abs(a_ns))
    phi_sf_n = phi_sf / np.max(np.abs(phi_sf))

    ax.plot(r_grid, B_bg, color="#7f7f7f", lw=1.6, ls="--", label="Bg B(r) = (1-7r^2/2)(1-r^2)^2")
    ax.plot(r_grid, a_sf_n, color="#1f77b4", lw=2.0, label="Linear flux a*(r) (stress-free)")
    ax.plot(r_grid, a_ns_n, color="#9467bd", lw=1.8, ls="-.", label="Linear flux a*(r) (no-slip)")
    ax.plot(r_grid, phi_sf_n, color="#ff7f0e", lw=1.6, label="Stream Im(phi*(r)) (stress-free)")
    ax.axvline(rs, color="#d62728", ls=":", lw=1.4, label="Reversal r_s = sqrt(2/7)")
    a_at_rs = sgn_sf * eval_rat_str_poly(np.array([rs]), tsf["a_r_monomials_re_im"][0])[0] / np.max(np.abs(a_sf))
    ax.scatter([rs], [a_at_rs], color="#d62728", s=50, zorder=6, edgecolor="black")
    ax.annotate("Normalized linear flux (-i w_9 = 1):\n" + r"$|a^*(r_s)| > 4.8197\times 10^{-5}$ (SF)" + "\n" + r"$|a^*(r_s)| > 5.3107\times 10^{-5}$ (NS)",
                xy=(rs, a_at_rs), xytext=(0.03, 0.94),
                arrowprops=dict(arrowstyle="->", color="#d62728", lw=0.9), fontsize=7.1, color="#b22222",
                bbox=dict(boxstyle="round,pad=0.24", fc="white", ec="#f4cccc", alpha=0.94))
    ax.axhline(0.0, color="black", lw=0.6, alpha=0.5)
    ax.set_xlim(0, 1.0)
    ax.set_ylim(-1.12, 1.38)
    ax.set_xlabel("Disk radius $r$")
    ax.set_ylabel("Scaled radial profile")
    ax.set_title(r"B. Thm 3b Disk Tearing ($\nu = \eta = 10^{-3}, R = 10^{-39}$)")
    ax.legend(loc="lower left", frameon=True, framealpha=0.95, fontsize=6.9)

    # Panel C: 2D linear flux eigenfunction contour on unit disk
    ax = axes[2]
    rr = np.linspace(0.0, 1.0, 72)
    tt = np.linspace(0.0, 2.0 * np.pi, 144)
    a_r = sgn_sf * eval_rat_str_poly(rr, tsf["a_r_monomials_re_im"][0])
    a_r = a_r / np.max(np.abs(a_r))
    RR, TT = np.meshgrid(rr, tt, indexing="ij")
    XX = RR * np.cos(TT)
    YY = RR * np.sin(TT)
    ZZ = np.outer(a_r, np.cos(2.0 * tt))

    im = ax.contourf(XX, YY, ZZ, levels=19, cmap="coolwarm")
    ax.contour(XX, YY, ZZ, levels=9, colors="k", linewidths=0.4, alpha=0.45)
    ax.add_patch(Circle((0, 0), 1.0, fill=False, edgecolor="black", lw=1.4))
    ax.add_patch(Circle((0, 0), rs, fill=False, edgecolor="#111111", lw=1.2, ls="--"))
    ax.set_aspect("equal")
    ax.set_xlim(-1.08, 1.08)
    ax.set_ylim(-1.08, 1.08)
    ax.set_xlabel(r"$x_1$")
    ax.set_ylabel(r"$x_2$")
    ax.set_title(r"C. Linear Flux Perturbation $\mathrm{Re}(a^* e^{2i\theta})$")
    plt.colorbar(im, ax=ax, fraction=0.046, pad=0.04)

    fig.suptitle(r"Purely Magnetic Resistive Tearing CAP on the Unit Disk (Stable at $\eta = 0$, Unstable at $\eta > 0$)",
                 fontsize=11.0, fontweight="bold", y=0.98)
    plt.tight_layout(rect=[0, 0, 1, 0.93])
    save_compact_png(fig, FIG_DIR / "fig2_resistive_tearing_and_disk_cap.png")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print("ALL FIGURES GENERATED SUCCESSFULLY.")
