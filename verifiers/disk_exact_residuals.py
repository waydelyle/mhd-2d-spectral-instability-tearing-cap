#!/usr/bin/env python3
"""Exact rational physical polynomials, uniform Chebyshev residuals, and outward boxes for disk CAP."""
import json
import sys
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from disk_radial_check import R, Q, DISK_DIR, rat, functions, background
import disk_mhd_verifier as dmv


def box(v, digits):
    ans = []
    for key, sgn in [("lo", 1), ("hi", -1)]:
        q = sgn * rat(v[key]) * 10**digits
        k = sgn * (int(q.p) // int(q.q))
        ans.append(("-" if k < 0 else "") + str(abs(k) // 10**digits) + "." + str(abs(k) % 10**digits).zfill(digits))
    return ans


def divide(p):
    if p[0]:
        raise ValueError("nonregular term")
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
    O, B = [background(c[k]) for k in ("Omega", "B")]
    nu, eta = map(rat, (c["nu"], c["eta"]))
    lr, li = map(rat, c["lambda"])
    phi, a = functions(c, m)
    om = [lap(p, m) for p in phi]
    jcur = [lap(p, m) for p in a]
    V = I = J = Q(0)
    for k, s in enumerate((-1, 1)):
        l = 1 - k
        vort = lr * om[k] + s * (li * om[l] + m * (O * om[l] - qop(O) * phi[l] - B * jcur[l] + qop(B) * a[l])) - nu * lap(om[k], m)
        ind = lr * a[k] + s * (li * a[l] + m * (O * a[l] - B * phi[l])) - eta * jcur[k]
        V += sup(vort)
        I += sup(ind)
        J += abs(jcur[k](1))
        slope = phi[k].derivative()(1)
        if phi[k](1) or a[k](1) or (slope if c["wall"] == "noslip" else om[k](1) - 2 * slope):
            raise ValueError("exact wall error")
    if max(V, I, J) >= Q(1, 10**20):
        raise ValueError("residual bound exceeded")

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


if __name__ == "__main__":
    results = {}
    for p in sorted(DISK_DIR.glob("*.json")):
        cert = json.loads(p.read_text(encoding="utf-8"))
        v = dmv.verify(cert)
        if v["verdict"] != "VERIFIED_PASS":
            raise ValueError(p.name)
        results[p.stem] = d = check_exact(cert, v)
        print(p.name, {k: t for k, t in d.items() if "upper" in k or k in ("real", "imag")}, flush=True)
    if len(results) != 4:
        raise ValueError("expected four modes")
