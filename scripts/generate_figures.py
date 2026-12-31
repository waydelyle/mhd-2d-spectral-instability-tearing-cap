#!/usr/bin/env python3
"""Generate 2 publication-grade PNG figures (<= 150 KB each) directly from verified repository data.

Enforces full single-read repository preflight, strict output destination safety
(dir_fd binding + symlink/special-file/containment rejection), isolated rendering,
complete PNG structure validation, and atomic dir_fd-relative publication.
"""

from __future__ import annotations

import hashlib
import math
import os
import secrets
import shutil
import stat
import sys
import tempfile
import unicodedata
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

_REPO_DEFAULT = Path(__file__).resolve().parent.parent
_VERIFIERS_DIR = _REPO_DEFAULT / "verifiers"
if str(_VERIFIERS_DIR) not in sys.path:
    sys.path.insert(0, str(_VERIFIERS_DIR))

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle
import mpmath as mp
import numpy as np
from PIL import Image

from verify_all import (
    DISK_ORDER,
    IMMUTABLE_FILE_SHA256,
    _require,
    check_no_symlink_ancestors,
    load_repo_snapshot,
    loads_strict_json,
    parse_strict_ascii_fraction,
    read_regular_file_bytes,
    resolve_safe_path,
    validate_png_bytes,
    validate_release_integrity,
)

FIG1_NAME = "fig1_howard_gupta_and_cap_summary.png"
FIG2_NAME = "fig2_resistive_tearing_and_disk_cap.png"
FIGURE_NAMES = (FIG1_NAME, FIG2_NAME)
MAX_PNG_BYTES = 150 * 1024

plt.rcParams.update(
    {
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
    }
)


def parse_arb_num(s: Any) -> float:
    if type(s) is int:
        val = float(s)
    elif type(s) is float:
        val = s
    elif type(s) is str:
        t = s.strip()
        if t.startswith("["):
            t = t[1:].split("+/-")[0].strip()
        val = float(t)
    else:
        raise ValueError(f"Unsupported numeric bound: {s!r}")
    _require(math.isfinite(val), f"Nonfinite figure bound: {s!r}")
    return val


def eval_rat_str_poly(r_arr: np.ndarray, str_list: list[str]) -> np.ndarray:
    _require(type(str_list) is list and len(str_list) > 0, "Empty rational polynomial")
    mp.mp.dps = 55
    coeffs = []
    for s in str_list:
        frac = parse_strict_ascii_fraction(s, "disk_exact_polynomials")
        coeffs.append(mp.mpf(frac.numerator) / mp.mpf(frac.denominator))
    out = np.zeros(len(r_arr), dtype=np.float64)
    for idx, rv in enumerate(r_arr):
        rm = mp.mpf(float(rv))
        acc = mp.mpf(0)
        for c in reversed(coeffs):
            acc = acc * rm + c
        fval = float(acc)
        _require(math.isfinite(fval), "Nonfinite polynomial evaluation")
        out[idx] = fval
    return out


def _render_compact_png_bytes(fig, tmp_dir: Path, name: str, max_colors: int = 192) -> bytes:
    raw_tmp = tmp_dir / f"raw_{name}"
    opt_tmp = tmp_dir / f"opt_{name}"
    fig.savefig(raw_tmp, bbox_inches="tight", pad_inches=0.12)
    plt.close(fig)
    with Image.open(raw_tmp) as im_src:
        im_rgb = im_src.convert("RGB")
        q = im_rgb.quantize(colors=max_colors, method=Image.Quantize.MEDIANCUT, dither=Image.Dither.NONE)
        q.save(opt_tmp, format="PNG", optimize=True, compress_level=9)
    raw_tmp.unlink()
    png_bytes = read_regular_file_bytes(opt_tmp)
    validate_png_bytes(png_bytes, name, max_bytes=MAX_PNG_BYTES, check_pil=True)
    return png_bytes


def _load_and_validate_inputs(snapshot) -> dict[str, Any]:
    b0 = loads_strict_json(
        snapshot.get_bytes("certs/reference_data/branch0_numerical.json"),
        "certs/reference_data/branch0_numerical.json",
        float_mode="float",
        require_trailing_lf=False,
    )
    b1 = loads_strict_json(
        snapshot.get_bytes("certs/reference_data/branch1_numerical.json"),
        "certs/reference_data/branch1_numerical.json",
        float_mode="float",
        require_trailing_lf=False,
    )
    summary = loads_strict_json(
        snapshot.get_bytes("certs/reference_data/verified_summary.json"),
        "certs/reference_data/verified_summary.json",
        float_mode="reject",
        require_trailing_lf=True,
    )
    exact_disk = loads_strict_json(
        snapshot.get_bytes("certs/reference_data/disk_exact_polynomials.json"),
        "certs/reference_data/disk_exact_polynomials.json",
        float_mode="reject",
        require_trailing_lf=True,
    )

    for label, bdata in (("branch0_numerical.json", b0), ("branch1_numerical.json", b1)):
        _require(type(bdata) is dict and "steps" in bdata, f"Malformed {label}")
        _require(type(bdata["steps"]) is list and len(bdata["steps"]) > 0, f"Empty steps in {label}")
        for row in bdata["steps"]:
            _require(type(row) is list and len(row) >= 3, f"Malformed row in {label}")
            _require(math.isfinite(float(row[0])) and math.isfinite(float(row[2])), f"Nonfinite step in {label}")

    _require(type(summary) is dict and set(summary) == {"counts", "plane", "disk"}, "Malformed verified_summary.json")
    distinct_plane_order = (
        "m2_b000",
        "m2_b005",
        "m2_b010",
        "m2_b015",
        "m2_b020",
        "m2_b025",
        "m2_b030",
        "m2_b035",
        "m2_b040",
        "m2_b0414",
        "m2_rev010",
        "m3_k10_b010",
    )
    for name in distinct_plane_order:
        _require(name in summary["plane"], f"Missing plane entry {name} in verified_summary.json")
        bnds = summary["plane"][name]["bounds"]
        kap = parse_arb_num(bnds["kappa"])
        rc = parse_arb_num(bnds["r_c"])
        gr = parse_arb_num(bnds["Re_lambda_lower"])
        _require(0.0 <= kap < 1.0 and rc > 0.0 and gr > 0.0, f"Invalid plane bounds for {name}")

    for name in DISK_ORDER:
        _require(name in summary["disk"], f"Missing disk entry {name} in verified_summary.json")
        bnds = summary["disk"][name]["bounds"]
        kap = parse_arb_num(bnds["kappa"])
        rad = parse_arb_num(bnds["lambda_radius"])
        _require(0.0 <= kap < 1.0 and rad > 0.0, f"Invalid disk bounds for {name}")

    _require(type(exact_disk) is dict and {"tear_stressfree", "tear_noslip"}.issubset(exact_disk), "Malformed disk_exact_polynomials.json")
    for k in ("tear_stressfree", "tear_noslip"):
        entry = exact_disk[k]
        _require(
            type(entry.get("a_r_monomials_re_im")) is list and len(entry["a_r_monomials_re_im"]) == 2,
            f"Malformed a_r_monomials_re_im in {k}",
        )
        _require(
            type(entry.get("phi_r_monomials_re_im")) is list and len(entry["phi_r_monomials_re_im"]) == 2,
            f"Malformed phi_r_monomials_re_im in {k}",
        )

    return {"b0": b0, "b1": b1, "summary": summary, "exact_disk": exact_disk}


def _build_fig1_bytes(inputs: dict[str, Any], tmp_dir: Path) -> bytes:
    b0 = inputs["b0"]
    b1 = inputs["b1"]
    summary = inputs["summary"]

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
        "m2_b000": 0.0,
        "m2_b005": 0.05,
        "m2_b010": 0.10,
        "m2_b015": 0.15,
        "m2_b020": 0.20,
        "m2_b025": 0.25,
        "m2_b030": 0.30,
        "m2_b035": 0.35,
        "m2_b040": 0.40,
        "m2_b0414": 0.414,
    }
    distinct_plane_order = [
        "m2_b000",
        "m2_b005",
        "m2_b010",
        "m2_b015",
        "m2_b020",
        "m2_b025",
        "m2_b030",
        "m2_b035",
        "m2_b040",
        "m2_b0414",
        "m2_rev010",
        "m3_k10_b010",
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

    ax1.plot(beta0, gr0, color="#1f77b4", lw=2.0, label="Mode 1 numerical branch (m = 2)")
    ax1.plot(beta1, gr1, color="#7f7f7f", lw=1.6, ls="--", label="Mode 2 numerical branch (m = 2)")
    ax1.scatter(
        std_betas,
        std_gr,
        s=48,
        marker="D",
        color="#d62728",
        edgecolor="black",
        lw=0.65,
        zorder=5,
        label="Certified Arb CAP (10 sampled beta values)",
    )
    ax1.axvline(0.42731950, color="#7f7f7f", ls=":", lw=1.2)
    ax1.axvline(0.58156855, color="#1f77b4", ls=":", lw=1.2)
    ax1.annotate(
        "Mode 2 neutral (num.)\n" + r"$\beta \approx 0.4273$",
        xy=(0.4273, 0.008),
        xytext=(0.04, 0.032),
        arrowprops=dict(arrowstyle="->", color="#555555", lw=0.9),
        fontsize=7.8,
        color="#333333",
        bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#dddddd", alpha=0.92),
    )
    ax1.annotate(
        "Mode 1 neutral (num.)\n" + r"$\beta \approx 0.5816$",
        xy=(0.5816, 0.008),
        xytext=(0.445, 0.165),
        arrowprops=dict(arrowstyle="->", color="#1f77b4", lw=0.9),
        fontsize=7.8,
        color="#1f77b4",
        bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#cfe2f3", alpha=0.92),
    )
    ax1.annotate(
        "Highest certified point\n" + r"$\beta = 0.414\ (r_c = 6\times 10^{-8})$",
        xy=(0.414, 0.1552),
        xytext=(0.03, 0.105),
        arrowprops=dict(arrowstyle="->", color="#d62728", lw=0.9),
        fontsize=7.8,
        color="#b22222",
        bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#f4cccc", alpha=0.94),
    )
    ax1.set_xlim(-0.02, 0.62)
    ax1.set_ylim(-0.005, 0.345)
    ax1.set_xlabel(r"Alfven-to-shear magnetic ratio $\beta$")
    ax1.set_ylabel(r"Linear growth rate $\mathrm{Re}(\lambda)$")
    ax1.set_title(r"A. Howard-Gupta Stabilization (10 Sampled $\beta$ Values, $m = 2$)")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95)

    x_idx = np.arange(len(all_labels))
    ax2.bar(
        x_idx,
        all_kappas,
        color=all_colors,
        alpha=0.86,
        edgecolor="black",
        lw=0.45,
        width=0.68,
        label="Contraction factor kappa (bars)",
    )
    ax2.axhline(1.0, color="black", ls="--", lw=1.1, label="Contraction barrier kappa = 1")
    ax2.set_ylim(0, 1.32)
    ax2.set_xticks(x_idx)
    ax2.set_xticklabels(all_labels, rotation=42, ha="right", fontsize=7.8)
    ax2.set_ylabel(r"Certified contraction factor $\kappa < 1$")
    ax2.set_title(r"B. 12 Distinct Whole-Plane + 4 Disk CAPs: $\kappa$ & Radius")

    ax2_r = ax2.twinx()
    ax2_r.spines["top"].set_visible(False)
    ax2_r.plot(
        x_idx,
        np.log10(all_radii),
        color="#111111",
        marker="o",
        ms=4.3,
        lw=1.4,
        ls="-",
        label=r"$\log_{10}$(certified eigenvalue radius)",
    )
    ax2_r.set_ylabel(r"$\log_{10}$(certified eigenvalue radius)")
    ax2_r.set_ylim(-44, 6)
    ax2_r.grid(False)

    h1, l1 = ax2.get_legend_handles_labels()
    h2, l2 = ax2_r.get_legend_handles_labels()
    ax2.legend(h1 + h2, l1 + l2, loc="upper left", frameon=True, framealpha=0.95, fontsize=7.6)

    fig.suptitle(
        "2D Incompressible MHD Spectral Instability: Whole-Plane & Finite-Dissipation Disk CAP Summary",
        fontsize=11.4,
        fontweight="bold",
        y=0.98,
    )
    plt.tight_layout(rect=[0, 0, 1, 0.93])
    return _render_compact_png_bytes(fig, tmp_dir, FIG1_NAME)


def _build_fig2_bytes(inputs: dict[str, Any], tmp_dir: Path) -> bytes:
    exact_disk = inputs["exact_disk"]
    tsf = exact_disk["tear_stressfree"]
    tns = exact_disk["tear_noslip"]

    fig, axes = plt.subplots(1, 3, figsize=(13.0, 4.35))

    ax = axes[0]
    nu_vals = np.logspace(-5.5, -0.8, 220)
    eta_curve = 4e-5 / nu_vals
    ax.fill_between(
        nu_vals,
        1e-6,
        np.minimum(eta_curve, 1e0),
        color="#2ca02c",
        alpha=0.22,
        label="Certified unstable: nu*eta <= 4e-5",
    )
    ax.plot(nu_vals, eta_curve, color="#2ca02c", lw=2.0, label="Boundary nu*eta = 4e-5 (Thm 3a)")

    pts = [
        (3e-3, 3e-3, "lambda* > 0.08847", (4.5e-3, 2.2e-2)),
        (1e-3, 1e-3, "lambda* > 0.09173", (2.6e-3, 1.8e-4)),
        (1e-4, 1e-4, "lambda* > 0.02412", (2.8e-4, 2.4e-5)),
        (1e-5, 1e-3, "lambda* > 0.14398", (1.2e-5, 1.6e-2)),
    ]
    for nv, ev, txt, xytext in pts:
        ax.scatter([nv], [ev], color="#d62728", s=48, edgecolor="black", lw=0.65, zorder=5)
        ax.annotate(
            txt,
            xy=(nv, ev),
            xytext=xytext,
            arrowprops=dict(arrowstyle="->", color="#444444", lw=0.85),
            fontsize=7.5,
        )

    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(4e-6, 1.2e-1)
    ax.set_ylim(4e-6, 1.2e-1)
    ax.set_xlabel("Viscosity nu")
    ax.set_ylabel("Resistivity eta")
    ax.set_title("A. Thm 3a Tearing Region (b = J_1(7r) e_theta, m = 2)")
    ax.legend(loc="lower left", frameon=True, framealpha=0.95, fontsize=7.4)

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
    ax.annotate(
        "Normalized linear flux (-i w_9 = 1):\n"
        + r"$|a^*(r_s)| > 4.8197\times 10^{-5}$ (SF)"
        + "\n"
        + r"$|a^*(r_s)| > 5.3107\times 10^{-5}$ (NS)",
        xy=(rs, a_at_rs),
        xytext=(0.03, 0.94),
        arrowprops=dict(arrowstyle="->", color="#d62728", lw=0.9),
        fontsize=7.1,
        color="#b22222",
        bbox=dict(boxstyle="round,pad=0.24", fc="white", ec="#f4cccc", alpha=0.94),
    )
    ax.axhline(0.0, color="black", lw=0.6, alpha=0.5)
    ax.set_xlim(0, 1.0)
    ax.set_ylim(-1.12, 1.38)
    ax.set_xlabel("Disk radius $r$")
    ax.set_ylabel("Scaled radial profile")
    ax.set_title(r"B. Thm 3b Disk Tearing ($\nu = \eta = 10^{-3}, R = 10^{-39}$)")
    ax.legend(loc="lower left", frameon=True, framealpha=0.95, fontsize=6.9)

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

    fig.suptitle(
        r"Purely Magnetic Resistive Tearing CAP on the Unit Disk (Stable at $\eta = 0$, Unstable at $\eta > 0$)",
        fontsize=11.0,
        fontweight="bold",
        y=0.98,
    )
    plt.tight_layout(rect=[0, 0, 1, 0.93])
    return _render_compact_png_bytes(fig, tmp_dir, FIG2_NAME)


def _norm_nfc_lower(p: str) -> str:
    return unicodedata.normalize("NFC", p).lower()


def _paths_alias(a: Path, b: Path) -> bool:
    if _norm_nfc_lower(os.fspath(a)) == _norm_nfc_lower(os.fspath(b)):
        return True
    try:
        return os.path.samefile(a, b)
    except OSError:
        return False


def _is_within_dir(target: Path, base_dir: Path) -> bool:
    t_str = os.fspath(target).rstrip("/")
    b_str = os.fspath(base_dir).rstrip("/")
    t_low = _norm_nfc_lower(t_str)
    b_low = _norm_nfc_lower(b_str)
    if t_low == b_low or t_low.startswith(b_low + "/"):
        return True
    cur = target
    while True:
        try:
            if os.path.samefile(cur, base_dir):
                return True
        except OSError:
            pass
        parent = cur.parent
        if parent == cur:
            return False
        cur = parent


def _collect_protected_inodes(repo_root: Path) -> set[tuple[int, int]]:
    canonical_rels = {f"figures/{name}" for name in FIGURE_NAMES}
    inodes: set[tuple[int, int]] = set()
    for dp, dns, fns in os.walk(os.fspath(repo_root), topdown=True, followlinks=False):
        rel_dir = "" if dp == os.fspath(repo_root) else os.path.relpath(dp, os.fspath(repo_root)).replace(os.sep, "/")
        for dn in dns:
            st = os.lstat(os.path.join(dp, dn))
            inodes.add((st.st_dev, st.st_ino))
        for fn in fns:
            rel_f = fn if not rel_dir else f"{rel_dir}/{fn}"
            if rel_f in canonical_rels:
                continue
            st = os.lstat(os.path.join(dp, fn))
            inodes.add((st.st_dev, st.st_ino))
    return inodes


def _classify_and_check_output_dir(repo_root: Path, out_dir: Path) -> tuple[bool, Path]:
    for comp in os.fspath(out_dir).split("/"):
        _require(comp.lower() != ".git", f"Refusing output directory inside .git: {out_dir}")
    git_dir = repo_root / ".git"
    if git_dir.exists():
        _require(not _is_within_dir(out_dir, git_dir), f"Refusing output directory inside .git: {out_dir}")

    canonical_dir = repo_root / "figures"
    is_canonical = False
    if out_dir.exists() and canonical_dir.exists() and _paths_alias(out_dir, canonical_dir):
        is_canonical = True
    if _is_within_dir(out_dir, repo_root):
        _require(
            is_canonical,
            f"Output directory inside repository must be canonical figures directory, got: {out_dir}",
        )
        return True, canonical_dir
    return False, out_dir


def _validate_target_entries(dir_fd: int, out_dir: Path, protected_inodes: set[tuple[int, int]]) -> None:
    for name in FIGURE_NAMES:
        try:
            st = os.lstat(name, dir_fd=dir_fd)
        except FileNotFoundError:
            continue
        _require(not stat.S_ISLNK(st.st_mode), f"Symlink target rejected: {out_dir / name}")
        _require(not stat.S_ISDIR(st.st_mode), f"Directory target rejected: {out_dir / name}")
        _require(stat.S_ISREG(st.st_mode), f"Special-file target rejected: {out_dir / name}")
        _require(
            (st.st_dev, st.st_ino) not in protected_inodes,
            f"Output target aliases protected repository file: {out_dir / name}",
        )


def _bind_output_ancestor(
    out_dir: Path,
    ancestor: Path,
    missing: list[str],
    protected_inodes: set[tuple[int, int]],
) -> tuple[int, tuple[int, int], list[str]]:
    open_flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0)
    st_anc = os.lstat(ancestor)
    _require(not stat.S_ISLNK(st_anc.st_mode) and stat.S_ISDIR(st_anc.st_mode), f"Output ancestor is not a directory: {ancestor}")
    anc_fd = os.open(os.fspath(ancestor), open_flags)
    try:
        st_fd = os.fstat(anc_fd)
        _require(stat.S_ISDIR(st_fd.st_mode), f"Bound descriptor is not a directory: {ancestor}")
        _require(
            (st_fd.st_dev, st_fd.st_ino) == (st_anc.st_dev, st_anc.st_ino),
            f"Output ancestor identity changed during open: {ancestor}",
        )
        if not missing:
            _validate_target_entries(anc_fd, out_dir, protected_inodes)
        return anc_fd, (st_fd.st_dev, st_fd.st_ino), list(missing)
    except Exception:
        os.close(anc_fd)
        raise


def _materialize_bound_dir_fd(anc_fd: int, missing: list[str]) -> int:
    open_flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0)
    cur_fd = os.dup(anc_fd)
    try:
        for comp in missing:
            try:
                os.mkdir(comp, 0o755, dir_fd=cur_fd)
            except FileExistsError:
                pass
            nxt_fd = os.open(comp, open_flags, dir_fd=cur_fd)
            os.close(cur_fd)
            cur_fd = nxt_fd
            st = os.fstat(cur_fd)
            _require(stat.S_ISDIR(st.st_mode), f"Non-directory encountered creating {comp!r}")
        return cur_fd
    except Exception:
        os.close(cur_fd)
        raise


def _publish_atomic_dir_fd(
    anc_fd: int,
    missing: list[str],
    out_dir: Path,
    bound_id: tuple[int, int],
    protected_inodes: set[tuple[int, int]],
    payloads: list[tuple[str, bytes]],
) -> None:
    st_anc = os.fstat(anc_fd)
    _require((st_anc.st_dev, st_anc.st_ino) == bound_id, "Bound output ancestor inode changed")
    dir_fd = _materialize_bound_dir_fd(anc_fd, missing)
    try:
        _validate_target_entries(dir_fd, out_dir, protected_inodes)
        for name, data in payloads:
            tmp_name = f".{name}.{os.getpid()}.{secrets.token_hex(8)}.tmp"
            create_flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0)
            tfd = os.open(tmp_name, create_flags, 0o644, dir_fd=dir_fd)
            replaced = False
            try:
                view = memoryview(data)
                written = 0
                while written < len(view):
                    n = os.write(tfd, view[written:])
                    _require(n > 0, f"Short write staging {name}")
                    written += n
                os.fsync(tfd)
                os.close(tfd)
                tfd = -1
                os.replace(tmp_name, name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
                replaced = True
            finally:
                if tfd >= 0:
                    os.close(tfd)
                if not replaced:
                    try:
                        os.unlink(tmp_name, dir_fd=dir_fd)
                    except OSError:
                        pass
    finally:
        os.close(dir_fd)


def run_generate(repo_root: Path, output_dir: Path | None, *, check_only: bool = False) -> int:
    root, _, _ = resolve_safe_path(repo_root, allow_missing_tail=False)
    raw_out = (root / "figures") if output_dir is None else output_dir

    anc_fd = -1
    bound_id: tuple[int, int] | None = None
    missing_dirs: list[str] = []
    protected_inodes: set[tuple[int, int]] = set()
    is_canonical = False
    out_dir = root / "figures"
    try:
        # 1. Validate & bind destination ancestor BEFORE preflight or any rendering
        if not check_only:
            resolved_out, ancestor, missing = resolve_safe_path(raw_out, allow_missing_tail=True)
            is_canonical, out_dir = _classify_and_check_output_dir(root, resolved_out)
            if is_canonical:
                ancestor = out_dir
                missing = []
            protected_inodes = _collect_protected_inodes(root)
            anc_fd, bound_id, missing_dirs = _bind_output_ancestor(out_dir, ancestor, missing, protected_inodes)

        # 2. Full single-read repo preflight BEFORE rendering
        snapshot = load_repo_snapshot(root)
        inputs = _load_and_validate_inputs(snapshot)
        integrity = validate_release_integrity(snapshot, check_pil=True)

        if check_only:
            print(
                f"CHECK-ONLY PASS: manifest={integrity['manifest_entries']} "
                f"pinned={integrity['immutable_pinned']} figures_validated=2",
                flush=True,
            )
            return 0

        # 3. Render both figures inside an isolated temporary directory and validate PNGs
        with tempfile.TemporaryDirectory(prefix="mhd_fig_render_") as td:
            tmp_dir = Path(td)
            fig1_bytes = _build_fig1_bytes(inputs, tmp_dir)
            fig2_bytes = _build_fig2_bytes(inputs, tmp_dir)

        if is_canonical:
            for name, payload in ((FIG1_NAME, fig1_bytes), (FIG2_NAME, fig2_bytes)):
                actual_sha = hashlib.sha256(payload).hexdigest()
                expected_sha = IMMUTABLE_FILE_SHA256[f"figures/{name}"]
                _require(
                    actual_sha == expected_sha,
                    f"Rendered canonical figure SHA-256 mismatch for {name}: {actual_sha} != {expected_sha}",
                )

        # 4. Materialize any missing subdirs relative to bound ancestor and publish atomically
        _require(bound_id is not None and anc_fd >= 0, "Output ancestor not bound")
        _publish_atomic_dir_fd(
            anc_fd,
            missing_dirs,
            out_dir,
            bound_id,
            protected_inodes,
            [(FIG1_NAME, fig1_bytes), (FIG2_NAME, fig2_bytes)],
        )
        for name, payload in ((FIG1_NAME, fig1_bytes), (FIG2_NAME, fig2_bytes)):
            print(f"Saved {out_dir / name} ({len(payload)} bytes)", flush=True)
        print("ALL FIGURES GENERATED SUCCESSFULLY.", flush=True)
        return 0
    finally:
        if anc_fd >= 0:
            os.close(anc_fd)


def selftest(repo_root: Path = _REPO_DEFAULT) -> int:
    root = Path(os.path.abspath(os.fspath(repo_root)))

    # Pre-validate clean baseline (--check-only + isolated external output)
    _require(run_generate(root, None, check_only=True) == 0, "baseline --check-only failed")
    with tempfile.TemporaryDirectory(prefix="mhd_fig_selftest_") as td:
        base = Path(td)
        clean_out = base / "clean_out"
        clean_out.mkdir()
        _require(run_generate(root, clean_out, check_only=False) == 0, "baseline render failed")
        for name in FIGURE_NAMES:
            validate_png_bytes(read_regular_file_bytes(clean_out / name), f"selftest:{name}", check_pil=True)

        def expect_fail_no_writes(label: str, fn, watch_dir: Path, before_names: set[str]) -> None:
            rejected = False
            try:
                fn()
            except (ValueError, OSError):
                rejected = True
            _require(rejected, f"Hostile figure control not rejected: {label}")
            after_names = {p.name for p in watch_dir.iterdir()} if watch_dir.exists() else set()
            _require(after_names == before_names, f"Unexpected writes on rejected control {label}: {after_names ^ before_names}")

        # 1. Dangling symlink target
        d1 = base / "dangling"
        d1.mkdir()
        (d1 / FIG1_NAME).symlink_to(base / "does_not_exist.png")
        expect_fail_no_writes("dangling_symlink", lambda: run_generate(root, d1), d1, {FIG1_NAME})

        # 2. Live symlink target
        d2 = base / "live_link"
        d2.mkdir()
        victim = base / "victim.txt"
        victim.write_bytes(b"KEEP_ME\n")
        (d2 / FIG1_NAME).symlink_to(victim)
        expect_fail_no_writes("live_symlink", lambda: run_generate(root, d2), d2, {FIG1_NAME})
        _require(victim.read_bytes() == b"KEEP_ME\n", "live symlink victim was modified")

        # 3. Symlinked parent directory
        real_parent = base / "real_parent"
        real_parent.mkdir()
        link_parent = base / "link_parent"
        link_parent.symlink_to(real_parent)
        expect_fail_no_writes("symlink_parent", lambda: run_generate(root, link_parent / "sub"), real_parent, set())

        # 4. Directory at target path
        d4 = base / "dir_target"
        d4.mkdir()
        (d4 / FIG2_NAME).mkdir()
        expect_fail_no_writes("dir_target", lambda: run_generate(root, d4), d4, {FIG2_NAME})

        # 5. FIFO special file at target path
        d5 = base / "fifo_target"
        d5.mkdir()
        os.mkfifo(d5 / FIG1_NAME)
        expect_fail_no_writes("fifo_target", lambda: run_generate(root, d5), d5, {FIG1_NAME})

        # 6. Non-canonical output inside repo_root
        rejected_in_repo = False
        try:
            run_generate(root, root / "certs")
        except ValueError:
            rejected_in_repo = True
        _require(rejected_in_repo, "non-canonical target inside repo_root not rejected")

        # 7. Corrupted input + tampered SHA256SUMS in isolated repo copy -> 0 PNG writes
        repo_copy = base / "repo_copy"
        shutil.copytree(root, repo_copy, ignore=shutil.ignore_patterns(".git"))
        d7 = base / "corrupt_out"
        d7.mkdir()
        sentinel = d7 / FIG1_NAME
        sentinel.write_bytes(b"SENTINEL_BYTES")
        # Tamper verified_summary.json
        bad_sum_path = repo_copy / "certs" / "reference_data" / "verified_summary.json"
        orig_sum_bytes = bad_sum_path.read_bytes()
        bad_sum_path.write_bytes(orig_sum_bytes.replace(b'"plane_certificates": 14', b'"plane_certificates": 99'))
        expect_fail_no_writes("corrupt_summary", lambda: run_generate(repo_copy, d7), d7, {FIG1_NAME})
        _require(sentinel.read_bytes() == b"SENTINEL_BYTES", "sentinel overwritten on corrupt input")
        bad_sum_path.write_bytes(orig_sum_bytes)

        # Tamper SHA256SUMS PNG entry
        sums_path = repo_copy / "SHA256SUMS"
        sums_orig = sums_path.read_bytes()
        bad_digest = "0" * 64
        sums_path.write_bytes(
            sums_orig.decode("utf-8")
            .replace(IMMUTABLE_FILE_SHA256[f"figures/{FIG1_NAME}"], bad_digest)
            .encode("utf-8")
        )
        expect_fail_no_writes("tampered_png_manifest", lambda: run_generate(repo_copy, d7), d7, {FIG1_NAME})
        _require(sentinel.read_bytes() == b"SENTINEL_BYTES", "sentinel overwritten on tampered SHA256SUMS")

    print("GENERATE_FIGURES SELFTEST PASS", flush=True)
    return 0


def _parse_cli(argv: list[str]) -> tuple[Path, Path | None, bool, bool]:
    repo_root: Path | None = None
    output_dir: Path | None = None
    check_only = False
    do_selftest = False
    i = 0
    while i < len(argv):
        arg = argv[i]
        if arg == "--check-only":
            check_only = True
            i += 1
        elif arg == "--selftest":
            do_selftest = True
            i += 1
        elif arg == "--repo-root":
            _require(i + 1 < len(argv), "--repo-root requires a path")
            val = Path(argv[i + 1])
            _require(repo_root is None or repo_root == val, "Conflicting repository root arguments")
            repo_root = val
            i += 2
        elif arg in ("-o", "--output-dir"):
            _require(i + 1 < len(argv), f"{arg} requires a path")
            output_dir = Path(argv[i + 1])
            i += 2
        elif arg.startswith("-"):
            raise ValueError(f"Unknown option: {arg}")
        else:
            val = Path(arg)
            _require(repo_root is None or repo_root == val, "Multiple positional repository roots provided")
            repo_root = val
            i += 1
    return (_REPO_DEFAULT if repo_root is None else repo_root), output_dir, check_only, do_selftest


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    repo_root, output_dir, check_only, do_selftest = _parse_cli(args)
    if do_selftest:
        return selftest(repo_root)
    return run_generate(repo_root, output_dir, check_only=check_only)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"GENERATE_FIGURES FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
