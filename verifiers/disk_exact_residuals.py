#!/usr/bin/env python3
"""Exact rational physical polynomials, uniform Chebyshev residuals, and outward boxes for disk CAP."""

from __future__ import annotations

import sys
from copy import deepcopy
from math import comb
from pathlib import Path

sys.dont_write_bytecode = True

_VERIFIERS_DIR = Path(__file__).resolve().parent
if str(_VERIFIERS_DIR) not in sys.path:
    sys.path.insert(0, str(_VERIFIERS_DIR))

from disk_radial_check import DISK_DIR, Q, R, background, functions, rat
import disk_mhd_verifier as dmv
from verify_all import (
    DISK_ORDER,
    REPO_ROOT,
    _require,
    load_repo_snapshot,
    loads_strict_json,
    validate_release_integrity,
)


def box(v, digits):
    _require(type(digits) is int and digits > 0, "digits must be positive integer")
    ans = []
    for key, sgn in [("lo", 1), ("hi", -1)]:
        q = sgn * rat(v[key]) * 10**digits
        k = sgn * (int(q.p) // int(q.q))
        ans.append(("-" if k < 0 else "") + str(abs(k) // 10**digits) + "." + str(abs(k) % 10**digits).zfill(digits))
    return ans


def divide(p):
    _require(not p[0], "nonregular term")
    return p // R


def lap(p, m):
    return p.derivative().derivative() + divide(p.derivative()) - m * m * divide(divide(p))


def qop(p):
    return p.derivative().derivative() + 3 * divide(p.derivative())


def sup(p):
    # r^k = 2^-k sum_j binom(k,j) T_|k-2j|(r)
    a = [Q(0)] * len(p)
    for k, z in enumerate(p):
        if z:
            for j in range(k + 1):
                a[abs(k - 2 * j)] += z * Q(comb(k, j), 2**k)
    return sum(map(abs, a), Q(0))


def outward(x, places=53):
    return box(dict(lo=0, hi=str(x)), places)[1]


def check_exact(c, v):
    m = c["m"]
    _require(type(m) is int and 2 <= m <= 32, "invalid m")
    _require(c.get("wall") in ("stressfree", "noslip"), "invalid wall")
    O, B = [background(c[k]) for k in ("Omega", "B")]
    nu, eta = map(rat, (c["nu"], c["eta"]))
    lr, li = map(rat, c["lambda"])
    phi, a = functions(c, m)
    om = [lap(p, m) for p in phi]
    jcur = [lap(p, m) for p in a]
    V = I = J = Q(0)
    for k, s in enumerate((-1, 1)):
        l = 1 - k
        vort = (
            lr * om[k]
            + s * (li * om[l] + m * (O * om[l] - qop(O) * phi[l] - B * jcur[l] + qop(B) * a[l]))
            - nu * lap(om[k], m)
        )
        ind = lr * a[k] + s * (li * a[l] + m * (O * a[l] - B * phi[l])) - eta * jcur[k]
        V += sup(vort)
        I += sup(ind)
        J += abs(jcur[k](1))
        slope = phi[k].derivative()(1)
        _require(
            not (phi[k](1) or a[k](1) or (slope if c["wall"] == "noslip" else om[k](1) - 2 * slope)),
            "exact wall error",
        )
    _require(bool(max(V, I, J) < Q(1, 10**20)), "residual bound exceeded")

    e = v["exact_endpoints"]

    def interval(s):
        return box({k: e[s + "_" + k] for k in ("lo", "hi")}, 39 if c["Omega"] == [0] else 21)

    return dict(
        real=interval("re"),
        imag=interval("im"),
        vorticity_sup_upper=outward(V),
        induction_sup_upper=outward(I),
        current_wall_upper=outward(J),
        dirichlet_and_velocity_wall="exact zero",
    )


def selftest(repo_root: Path = REPO_ROOT) -> int:
    snapshot = load_repo_snapshot(repo_root)
    base = loads_strict_json(
        snapshot.get_bytes("certs/disk/tear_stressfree.json"),
        "certs/disk/tear_stressfree.json",
        float_mode="float",
        require_trailing_lf=True,
    )
    v_ok = dmv.verify(deepcopy(base))
    _require(v_ok["verdict"] == "VERIFIED_PASS", "exact residuals baseline verify failed")
    d_ok = check_exact(deepcopy(base), v_ok)
    _require(d_ok["dirichlet_and_velocity_wall"] == "exact zero", "exact residuals baseline failed")

    bad = deepcopy(base)
    bad["lambda"] = ["0.5", "0"]
    rejected = False
    try:
        check_exact(bad, v_ok)
    except ValueError:
        rejected = True
    _require(rejected, "corrupted lambda not rejected by exact residuals check")

    validate_release_integrity(snapshot)
    print("DISK_EXACT_RESIDUALS SELFTEST PASS")
    return 0


def _parse_cli(argv: list[str]) -> tuple[Path, bool]:
    repo_root = REPO_ROOT
    do_selftest = False
    i = 0
    while i < len(argv):
        if argv[i] == "--selftest":
            do_selftest = True
            i += 1
        elif argv[i] == "--repo-root":
            _require(i + 1 < len(argv), "--repo-root requires a path")
            repo_root = Path(argv[i + 1])
            i += 2
        else:
            raise ValueError(f"Unknown argument: {argv[i]}")
    return repo_root, do_selftest


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    repo_root, do_selftest = _parse_cli(args)
    if do_selftest:
        return selftest(repo_root)

    snapshot = load_repo_snapshot(repo_root)
    ref_poly = loads_strict_json(
        snapshot.get_bytes("certs/reference_data/disk_exact_polynomials.json"),
        "certs/reference_data/disk_exact_polynomials.json",
        float_mode="reject",
        require_trailing_lf=True,
    )
    results = {}
    for stem in sorted(DISK_ORDER):
        rel = f"certs/disk/{stem}.json"
        cert = loads_strict_json(snapshot.get_bytes(rel), rel, float_mode="float", require_trailing_lf=True)
        v = dmv.verify(cert)
        _require(v["verdict"] == "VERIFIED_PASS", f"disk verify failed on {rel}")
        results[stem] = d = check_exact(cert, v)
        for field, val in d.items():
            _require(ref_poly[stem].get(field) == val, f"reference polynomial mismatch on {stem}.{field}")
        print(f"{stem}.json", {k: t for k, t in d.items() if "upper" in k or k in ("real", "imag")}, flush=True)
    _require(len(results) == 4, "expected four modes")
    validate_release_integrity(snapshot)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"DISK_EXACT_RESIDUALS FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
