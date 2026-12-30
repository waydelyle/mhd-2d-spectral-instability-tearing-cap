#!/usr/bin/env python3
"""Independent exact rational monomials in r and 60-decimal physical disk ODE check."""
import json
import sys
from fractions import Fraction
from pathlib import Path
from flint import fmpq as Q, fmpq_poly as P
from mpmath import mp

mp.dps = 60
REPO_ROOT = Path(__file__).resolve().parent.parent
DISK_DIR = REPO_ROOT / "certs" / "disk"
R = P([0, 1])
X = 2 * R**2 - 1


def rat(v):
    a = Fraction(v)
    return Q(a.numerator, a.denominator)


def mpq(t):
    return mp.mpf(int(t.p)) / int(t.q)


def background(a):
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
    p = P([0, 0] + [f[k] / ((k + 2)**2 - m * m) if f[k] else Q(0) for k in range(len(f))])
    return p - p(1) * R**m


def functions(c, m):
    phi, a = [], []
    for part in (0, 1):
        w, y = [expand([z[part] for z in c[key]], m) for key in ("w", "y")]
        p = invert(invert(w, m), m)
        slope = p.derivative()(1)
        t = slope / (2 * m) if c["wall"] == "stressfree" else -slope / 2
        phi.append(p + t * (R**(m + 2) - R**m))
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
    phi, a = functions(c, m)
    Pj, Aj = jets(phi, 4), jets(a, 2)
    Oj, Bj = [jets([background(c[key]), P([])], 2) for key in ("Omega", "B")]
    lam = mp.mpc(*map(mp.mpf, c["lambda"]))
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
        vort = lam * om + mp.j * m * (O * om - (ddO + 3 * dO / r) * p - B * jcur + (ddB + 3 * dB / r) * g) - nu * lap(om, dom, ddom)
        ind = lam * g + mp.j * m * (O * g - B * p) - eta * jcur
        fields.append((r, abs(vort), abs(ind)))
    wall = [abs(p), abs(g), abs(om - 2 * dp if c["wall"] == "stressfree" else dp), abs(jcur)]
    maxima = [max(row[i] for row in fields) for i in (1, 2)]
    if max(*maxima, *wall) > mp.mpf("1e-20"):
        raise ValueError("unexpected physical residual")
    result = dict(
        max_vorticity=str(maxima[0]),
        max_induction=str(maxima[1]),
        phi_wall=str(wall[0]),
        a_wall=str(wall[1]),
        velocity_wall=str(wall[2]),
        current_wall=str(wall[3]),
    )
    if c["Omega"] == [0]:
        if m != 2 or background(c["B"]) != (1 - Q(7, 2) * R**2) * (1 - R**2)**2:
            raise ValueError("wrong reversal profile")
        if any(a[1]) or any(a[0][k] for k in range(1, len(a[0]), 2)):
            raise ValueError("broken real symmetry")
        z = abs(sum(a[0][k] * Q(2, 7)**(k // 2) for k in range(0, len(a[0]), 2)))
        lb = z - Q(2, 7) * rat(v["exact_endpoints"]["g_radius"])
        if not lb > 0:
            raise ValueError("reversal flux lower bound not positive")
        result.update(reversal_a_abs_lower_exact=str(lb), reversal_a_abs_lower_approx=str(mpq(lb)))
    return result


if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import disk_mhd_verifier as dmv

    report = {}
    for path in sorted(DISK_DIR.glob("*.json")):
        cert = json.loads(path.read_text(encoding="utf-8"))
        v = dmv.verify(cert)
        if v["verdict"] != "VERIFIED_PASS":
            raise ValueError(path.name)
        report[path.stem] = a = check_certificate(cert, v)
        print(path.name, {k: x for k, x in a.items() if "exact" not in k}, flush=True)
    if len(report) != 4:
        raise ValueError("expected four certificates")
