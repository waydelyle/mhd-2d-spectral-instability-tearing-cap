#!/usr/bin/env python3
"""Independent exact rational monomials in r and 60-decimal physical disk ODE check."""

from __future__ import annotations

import sys
from copy import deepcopy
from pathlib import Path

sys.dont_write_bytecode = True

_VERIFIERS_DIR = Path(__file__).resolve().parent
if str(_VERIFIERS_DIR) not in sys.path:
    sys.path.insert(0, str(_VERIFIERS_DIR))

from flint import fmpq as Q, fmpq_poly as P
from mpmath import mp

from verify_all import (
    DISK_ORDER,
    REPO_ROOT,
    _require,
    load_repo_snapshot,
    loads_strict_json,
    parse_strict_ascii_fraction,
    validate_release_integrity,
)

mp.dps = 60
DISK_DIR = REPO_ROOT / "certs" / "disk"
R = P([0, 1])
X = 2 * R**2 - 1


def rat(v):
    a = parse_strict_ascii_fraction(v, "disk_radial_scalar")
    return Q(a.numerator, a.denominator)


def mpq(t):
    return mp.mpf(int(t.p)) / int(t.q)


def background(a):
    _require(type(a) is list and len(a) > 0, "invalid background polynomial")
    return sum(rat(t) * X**k for k, t in enumerate(a))


def expand(coeff, m):
    u, v = P([1]), R
    f = P([])
    for a in coeff:
        f += rat(a) * u
        u, v = v, 2 * R * v - u
        u, v = v, 2 * R * v - u
    return R**m * f


def invert(f, m):
    p = P([0, 0] + [f[k] / ((k + 2) ** 2 - m * m) if f[k] else Q(0) for k in range(len(f))])
    return p - p(1) * R**m


def functions(c, m):
    _require(type(m) is int and 2 <= m <= 32, "invalid m")
    _require(c.get("wall") in ("stressfree", "noslip"), "invalid wall")
    phi, a = [], []
    for part in (0, 1):
        w, y = [expand([z[part] for z in c[key]], m) for key in ("w", "y")]
        p = invert(invert(w, m), m)
        slope = p.derivative()(1)
        t = slope / (2 * m) if c["wall"] == "stressfree" else -slope / 2
        phi.append(p + t * (R ** (m + 2) - R**m))
        a.append(invert(y, m))
    return phi, a


def jets(polys, k):
    rows = []
    for _ in range(k + 1):
        rows.append(polys)
        polys = [p.derivative() for p in polys]
    return rows


def check_certificate(c, v):
    m = c["m"]
    _require(type(m) is int and 2 <= m <= 32, "invalid m")
    _require(c.get("wall") in ("stressfree", "noslip"), "invalid wall")
    phi, a = functions(c, m)
    Pj, Aj = jets(phi, 4), jets(a, 2)
    Oj, Bj = [jets([background(c[key]), P([])], 2) for key in ("Omega", "B")]
    lam_vals = []
    for x in c["lambda"]:
        q = rat(x)
        lam_vals.append(mp.mpf(x) if (type(x) is str and "/" not in x) else mpq(q))
    lam = mp.mpc(*lam_vals)
    nu, eta = map(lambda x: mpq(rat(x)), (c["nu"], c["eta"]))
    fields = []
    for point in [Q(1, 10**k) for k in (6, 5, 4, 3)] + [Q(k, 100) for k in range(1, 101)]:
        r = mpq(point)

        def evaljet(j):
            return [mp.mpc(mpq(p(point)), mpq(q(point))) for p, q in j]

        p, dp, ddp, d3, d4 = evaljet(Pj)
        g, dg, ddg = evaljet(Aj)
        O, dO, ddO = evaljet(Oj)
        B, dB, ddB = evaljet(Bj)

        def lap(t, u, vv):
            return vv + u / r - m * m * t / r**2

        om = lap(p, dp, ddp)
        jcur = lap(g, dg, ddg)
        dom = d3 + ddp / r - (1 + m * m) * dp / r**2 + 2 * m * m * p / r**3
        ddom = d4 + d3 / r - (2 + m * m) * ddp / r**2 + (2 + 4 * m * m) * dp / r**3 - 6 * m * m * p / r**4
        vort = (
            lam * om
            + mp.j * m * (O * om - (ddO + 3 * dO / r) * p - B * jcur + (ddB + 3 * dB / r) * g)
            - nu * lap(om, dom, ddom)
        )
        ind = lam * g + mp.j * m * (O * g - B * p) - eta * jcur
        fields.append((r, abs(vort), abs(ind)))
    wall = [abs(p), abs(g), abs(om - 2 * dp if c["wall"] == "stressfree" else dp), abs(jcur)]
    maxima = [max(row[i] for row in fields) for i in (1, 2)]
    _require(bool(max(*maxima, *wall) <= mp.mpf("1e-20")), "unexpected physical residual")
    result = dict(
        max_vorticity=str(maxima[0]),
        max_induction=str(maxima[1]),
        phi_wall=str(wall[0]),
        a_wall=str(wall[1]),
        velocity_wall=str(wall[2]),
        current_wall=str(wall[3]),
    )
    if c["Omega"] == [0]:
        _require(
            m == 2 and background(c["B"]) == (1 - Q(7, 2) * R**2) * (1 - R**2) ** 2,
            "wrong reversal profile",
        )
        _require(
            not any(a[1]) and not any(a[0][k] for k in range(1, len(a[0]), 2)),
            "broken real symmetry",
        )
        z = abs(sum(a[0][k] * Q(2, 7) ** (k // 2) for k in range(0, len(a[0]), 2)))
        lb = z - Q(2, 7) * rat(v["exact_endpoints"]["g_radius"])
        _require(bool(lb > 0), "reversal flux lower bound not positive")
        result.update(reversal_a_abs_lower_exact=str(lb), reversal_a_abs_lower_approx=str(mpq(lb)))
    return result


def selftest(repo_root: Path = REPO_ROOT) -> int:
    import disk_mhd_verifier as dmv

    snapshot = load_repo_snapshot(repo_root)
    base = loads_strict_json(
        snapshot.get_bytes("certs/disk/tear_stressfree.json"),
        "certs/disk/tear_stressfree.json",
        float_mode="float",
        require_trailing_lf=True,
    )
    v_ok = dmv.verify(deepcopy(base))
    _require(v_ok["verdict"] == "VERIFIED_PASS", "radial baseline verify failed")
    res_ok = check_certificate(deepcopy(base), v_ok)
    _require("reversal_a_abs_lower_exact" in res_ok, "radial baseline missing reversal lower bound")

    bad = deepcopy(base)
    bad["lambda"] = ["0.5", "0"]
    rejected = False
    try:
        check_certificate(bad, v_ok)
    except ValueError:
        rejected = True
    _require(rejected, "corrupted lambda not rejected by radial check")

    validate_release_integrity(snapshot)
    print("DISK_RADIAL_CHECK SELFTEST PASS")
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
    import disk_mhd_verifier as dmv

    args = sys.argv[1:] if argv is None else argv
    repo_root, do_selftest = _parse_cli(args)
    if do_selftest:
        return selftest(repo_root)

    snapshot = load_repo_snapshot(repo_root)
    report = {}
    for stem in sorted(DISK_ORDER):
        rel = f"certs/disk/{stem}.json"
        cert = loads_strict_json(snapshot.get_bytes(rel), rel, float_mode="float", require_trailing_lf=True)
        v = dmv.verify(cert)
        _require(v["verdict"] == "VERIFIED_PASS", f"disk verify failed on {rel}")
        report[stem] = a = check_certificate(cert, v)
        print(f"{stem}.json", {k: x for k, x in a.items() if "exact" not in k}, flush=True)
    _require(len(report) == 4, "expected four certificates")
    validate_release_integrity(snapshot)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"DISK_RADIAL_CHECK FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
