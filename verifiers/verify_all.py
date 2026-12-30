#!/usr/bin/env python3
"""Master end-to-end verification suite for the 2D MHD CAP repository.

Verifies:
  1. All 14 Theorem 1 whole-plane certificates (12 distinct eigenpairs, 11 magnetized)
     via plane_mhd_verifier.py + plane_profile_gate.py + exact rational radii check.
  2. All 4 Theorem 3b finite-dissipation disk certificates via disk_mhd_verifier.py
     + exact rational radii check + 60-dps radial & reversal flux amplitude check.
  3. All 9 Theorem 3a variational tearing trial pairs via tearing_variational_cert.py.
  4. Hostile negative controls across all three domains (plane, disk, tearing, profile gate)
     including zero-straddling ball regression tests.
  5. Writes certs/reference_data/verified_summary.json with exact verified bounds.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
from concurrent.futures import ProcessPoolExecutor, as_completed
from copy import deepcopy
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

sys.dont_write_bytecode = True
for _k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[_k] = "1"

VERIFIERS_DIR = Path(__file__).resolve().parent
REPO_ROOT = VERIFIERS_DIR.parent
sys.path.insert(0, str(VERIFIERS_DIR))

from flint import acb, arb, ctx
import plane_mhd_verifier as pmv
import plane_profile_gate as ppg
import disk_mhd_verifier as dmv
import disk_radial_check as drc
import tearing_variational_cert as tvc

PLANE_DIR = REPO_ROOT / "certs" / "plane"
DISK_DIR = REPO_ROOT / "certs" / "disk"
TEARING_JSON = REPO_ROOT / "certs" / "tearing" / "tearing_certs.json"
SUMMARY_OUT = REPO_ROOT / "certs" / "reference_data" / "verified_summary.json"

PLANE_ORDER = [
    "pc1_euler_beta0",
    "pc2_mhd_beta010",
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
DISK_ORDER = ["shear_stressfree", "shear_noslip", "tear_stressfree", "tear_noslip"]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def check_exact_radii(path: Path, result: dict, is_disk: bool = False) -> None:
    q = {k: Fraction(t) for k, t in result["exact_endpoints"].items()}
    require(all(x.denominator & (x.denominator - 1) == 0 for x in q.values()), f"non-dyadic endpoint in {path.name}")
    c = json.loads(path.read_text(encoding="utf-8"), parse_float=Decimal)
    r = Fraction(c["radius" if is_disk else "r_0"])
    z2 = q["Z2" if is_disk else "Z2_r0"]
    p = q["p" if is_disk else "p_r0"]
    k = q["Z0"] + q["Z1"] + z2 * r
    require(min(q["Y0"], q["Z0"], z2) >= 0 and q["Z1"] > 0 and r > 0, f"sign failure in {path.name}")
    require(k <= q["kappa"] < 1 and q["Y0"] + (k - 1) * r <= p < 0, f"radii poly failure in {path.name}")
    require(q["Y0"] + k * r < r, f"contraction self-map failure in {path.name}")
    if is_disk:
        require(min(q["re_lo"], q["f_lower"], q["g_lower"]) > 0, f"disk positivity failure in {path.name}")
    else:
        require(min(q["Re_lambda_lower"], q["v_norm_lower"]) > 0, f"plane positivity failure in {path.name}")
        require((q["Bu_norm_lower"] > 0) == c["require_magnetic"], f"magnetic flag mismatch in {path.name}")


def _verify_plane_one(name: str):
    p = PLANE_DIR / f"{name}.json"
    cert = json.loads(p.read_text(encoding="utf-8"))
    g = ppg.gate(cert)
    require(g["theorem1"], f"profile gate failed on {name}")
    res = pmv.verify_certificate_file(p)
    require(res["verdict"] == "VERIFIED_PASS" and all(res["checks"].values()), f"plane verify failed on {name}: {res.get('reason')}")
    check_exact_radii(p, res, is_disk=False)
    return name, res, g


def _verify_disk_one(name: str):
    p = DISK_DIR / f"{name}.json"
    cert = json.loads(p.read_text(encoding="utf-8"))
    res = dmv.verify(cert)
    require(res["verdict"] == "VERIFIED_PASS" and all(res["checks"].values()), f"disk verify failed on {name}: {res.get('reason')}")
    check_exact_radii(p, res, is_disk=True)
    rad = drc.check_certificate(cert, res)
    return name, res, rad


def run_plane_controls() -> int:
    base = json.loads((PLANE_DIR / "pc2_mhd_beta010.json").read_text(encoding="utf-8"))
    pc1 = json.loads((PLANE_DIR / "pc1_euler_beta0.json").read_text(encoding="utf-8"))
    cases = []

    c = deepcopy(base)
    for z in [c["c_bar"]] + [z for k in ("v_bar", "ell", "s_plus_bar", "s_minus_bar") for z in c[k]]:
        z["im"] = str(Decimal(z["im"]).copy_negate())
    cases.append(("conjugate_stable", c, ["strict_instability_Re_lambda_gt_0"]))

    c = deepcopy(base)
    c["s_plus_bar"][0] = {"re": "10", "im": "0"}
    cases.append(("bad_inverse", c, "Neumann series failed"))

    c = deepcopy(base)
    c["v_bar"][-1] = {"re": "1e-4", "im": "0"}
    cases.append(("corrupt_tail", c, ["p_r0_strictly_negative"]))

    c = deepcopy(base)
    for key in ("v_bar", "ell"):
        c[key] = c[key][:10]
    cases.append(("underresolved", c, ["Z0_plus_Z1_lt_1", "p_r0_strictly_negative", "kappa_lt_1"]))

    cases.append(("fake_magnetic", dict(pc1, require_magnetic=True), ["magnetic_component_nontrivial"]))
    cases.append(("simple_omega", dict(base, omega_poly=[1, 0, -1]), "Omega fails finite energy"))
    cases.append(("simple_B", dict(base, b_poly=[1, 0, -1]), "B fails finite energy"))
    cases.append(("constant_shift", dict(base, omega_poly=["1.5"] + base["omega_poly"][1:]), "Omega fails finite energy"))
    cases.append(("simple_T", dict(base, profile_basis="chebyshev_T", omega_poly=[[1, 2], 0, [-1, 2]]), "Omega fails finite energy"))
    cases.append(("tiny_nonzero", dict(base, b_poly=["1e-500", 0, 0]), "B fails finite energy"))
    cases.append(("NaN", dict(base, c_bar={"re": "NaN", "im": 1}), "finite decimal"))
    cases.append(("interval", dict(base, nu="1 +/- .01"), "finite decimal"))
    cases.append(("nonreal", dict(base, b_poly=[{"re": 1, "im": "1e-200"}]), "finite decimal"))
    cases.append(("zero_denominator", dict(base, nu=[1, 0]), "Fraction"))
    cases.append(("false_string", dict(base, require_magnetic="false"), "must be boolean"))
    for i, mval in enumerate([1, -2, True, 2.5, "2"]):
        cases.append((f"bad_mode_{i}", dict(base, m=mval), "integer >= 2"))
    for key in ("skip_tail", "claimed_Z1", "override_Z1"):
        cases.append((key, dict(base, **{key: True}), "Unexpected certificate key"))

    for name, cert, expected in cases:
        v = pmv.verify_ideal_mhd_hg(cert)
        require(v["verdict"] == "REJECTED", f"plane control {name} was NOT rejected")
        failed = [k for k, ok in v.get("checks", {}).items() if not ok]
        if isinstance(expected, list):
            require(failed == expected, f"plane control {name} failed checks {failed} != {expected}")
        else:
            require(expected in v.get("reason", ""), f"plane control {name} reason {v.get('reason')} missing {expected}")

    # Zero-straddling ball regression test
    ctx.dps = 65
    z = acb(arb(1e-5, 1e-4), 0)
    one = arb(1)
    require(pmv.norm_nu([z], one) >= arb("0.00011").upper(), "zero-straddling upper norm failed")
    require(pmv.lower_norm([z], one).is_zero(), "zero-straddling lower norm failed")
    require(dmv.norm([z], one) >= arb("0.00011").upper(), "disk zero-straddling norm failed")
    return len(cases) + 1


def run_disk_controls() -> int:
    c = json.loads((DISK_DIR / "shear_stressfree.json").read_text(encoding="utf-8"))
    t = json.loads((DISK_DIR / "tear_stressfree.json").read_text(encoding="utf-8"))
    k = deepcopy(c)
    k["w"][-1] = ["1e-5", "0"]
    tests = [
        ("tail_override", dict(c, claimed_Z1="0"), ["input key"]),
        ("nan", dict(c, radius="NaN"), ["Fraction"]),
        ("float", dict(c, eta=0.001), ["rational string"]),
        ("bad_weight", dict(c, rho="0.99"), ["rho"]),
        ("zero_eta", dict(c, eta=0), ["positive parameters"]),
        ("bad_symmetry", dict(t, **{"lambda": [t["lambda"][0], "1e-50"]}), ["symmetry"]),
        ("undersized_ball", dict(c, radius="1e-50"), ["p_negative"]),
        ("corrupt_tail", k, ["p_negative"]),
        ("wrong_wall", dict(c, wall="noslip"), ["p_negative"]),
        ("truncation", dict(c, w=c["w"][:10], y=c["y"][:10], M=35), ["Z0_plus_Z1_lt_1", "kappa_lt_1"]),
        ("negative_growth", dict(c, **{"lambda": ["-0.2", c["lambda"][1]]}), ["growth_positive"]),
        ("zero_a", dict(c, y=[["0", "0"]] * len(c["y"])), ["a_nonzero"]),
        ("large_ball", dict(c, radius="0.1"), ["phi_nonzero", "a_nonzero", "kappa_lt_1"]),
    ]
    for name, cert, expect in tests:
        v = dmv.checked(cert)
        failed = [kk for kk, ok in v.get("checks", {}).items() if not ok]
        require(
            v["verdict"] == "REJECTED" and all(e in failed or e in v.get("reason", "") for e in expect),
            f"disk control {name} unexpected result: {v}",
        )
    return len(tests)


def run_tearing_controls() -> int:
    data = json.loads(TEARING_JSON.read_text(encoding="utf-8"))
    rec = deepcopy(data["certificates"][1])  # nu=eta=1e-3
    # Control 1: violate boundary condition F(1) != 0
    Aq = tvc.fmpq_poly([tvc.rat(s) for s in rec["A"]])
    Fq_bad = tvc.fmpq_poly([tvc.rat("1")] + [tvc.rat(s) for s in rec["F"][1:]])
    raised = False
    try:
        tvc.Q(Aq, Fq_bad, tvc.rat(rec["nu"]), tvc.rat(rec["eta"]), tvc.rat(rec["lam"]))
    except AssertionError:
        raised = True
    require(raised, "tearing BC violation control not rejected")
    # Control 2: excessive growth rate lam = 0.5
    Fq = tvc.fmpq_poly([tvc.rat(s) for s in rec["F"]])
    q_bad, _ = tvc.Q(Aq, Fq, tvc.rat(rec["nu"]), tvc.rat(rec["eta"]), tvc.rat("0.5"))
    require(not tvc.certified(q_bad), "tearing excessive-lambda control not rejected")
    return 2


def main() -> int:
    workers = min(4, os.cpu_count() or 2)
    print("=== 1. Verifying 14 Theorem 1 Whole-Plane Certificates (12 distinct eigenpairs) ===", flush=True)
    plane_results = {}
    with ProcessPoolExecutor(max_workers=workers) as pool:
        futs = [pool.submit(_verify_plane_one, name) for name in PLANE_ORDER]
        for fut in as_completed(futs):
            name, res, g = fut.result()
            plane_results[name] = dict(
                verdict=res["verdict"],
                N=res["N"],
                nu=res["nu"],
                dps=res["dps"],
                bounds=res["bounds"],
                exact_endpoints=res["exact_endpoints"],
                profile_gate=g,
            )
            print(f"  [PASS] {name:16s} kappa={res['bounds']['kappa'][:10]} Re(lam)>={res['bounds']['Re_lambda_lower'][:12]}", flush=True)

    print("\n=== 2. Verifying 4 Theorem 3b Finite-Dissipation Disk Certificates ===", flush=True)
    disk_results = {}
    with ProcessPoolExecutor(max_workers=workers) as pool:
        futs = [pool.submit(_verify_disk_one, name) for name in DISK_ORDER]
        for fut in as_completed(futs):
            name, res, rad = fut.result()
            disk_results[name] = dict(
                verdict=res["verdict"],
                N=res["N"],
                M=res["M"],
                dps=res["dps"],
                pure_real_symmetry=res["pure_real_symmetry"],
                bounds=res["bounds"],
                exact_endpoints=res["exact_endpoints"],
                radial_check=rad,
            )
            extra = f" |a*(r_s)|>{rad['reversal_a_abs_lower_approx'][:12]}" if "reversal_a_abs_lower_approx" in rad else ""
            print(f"  [PASS] {name:18s} kappa={res['bounds']['kappa'][:10]} Re(lam)>={res['bounds']['re_lo'][:14]}{extra}", flush=True)

    print("\n=== 3. Verifying 9 Theorem 3a Variational Tearing Trial Pairs ===", flush=True)
    tvc.self_audit()
    recs = json.loads(TEARING_JSON.read_text(encoding="utf-8"))["certificates"]
    tearing_ok = sum(1 for r in recs if tvc.report(r))
    require(tearing_ok == 9 and len(recs) == 9, f"tearing certs failed: {tearing_ok}/{len(recs)}")

    print("\n=== 4. Running Hostile Negative Controls & Self-Tests ===", flush=True)
    n_plane_ctrl = run_plane_controls()
    n_disk_ctrl = run_disk_controls()
    n_tear_ctrl = run_tearing_controls()
    require(ppg.selftest() == 0, "plane_profile_gate selftest failed")
    print(f"  [PASS] Hostile controls rejected: {n_plane_ctrl} plane + {n_disk_ctrl} disk + {n_tear_ctrl} tearing + profile gate selftest", flush=True)

    summary = dict(
        counts=dict(
            plane_certificates=len(plane_results),
            plane_distinct_eigenpairs=12,
            plane_magnetized_distinct=11,
            disk_certificates=len(disk_results),
            tearing_trial_pairs=tearing_ok,
            hostile_controls_rejected=n_plane_ctrl + n_disk_ctrl + n_tear_ctrl,
        ),
        plane={k: plane_results[k] for k in PLANE_ORDER},
        disk={k: disk_results[k] for k in DISK_ORDER},
    )
    SUMMARY_OUT.write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(f"\nALL CHECKS PASSED. Wrote {SUMMARY_OUT.relative_to(REPO_ROOT)}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
