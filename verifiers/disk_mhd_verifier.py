#!/usr/bin/env python3
"""Infinite-dimensional finite-dissipation disk MHD CAP verifier.

No external inverses, floating point data, or unproved tail claims.
"""

from __future__ import annotations

import os
import sys
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path

sys.dont_write_bytecode = True
for _key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ.setdefault(_key, "1")

_VERIFIERS_DIR = Path(__file__).resolve().parent
if str(_VERIFIERS_DIR) not in sys.path:
    sys.path.insert(0, str(_VERIFIERS_DIR))

from flint import acb, acb_mat, arb, ctx

from verify_all import (
    REPO_ROOT,
    _require,
    dumps_strict_json,
    load_strict_json_file,
    loads_strict_json,
    parse_strict_ascii_fraction,
)

ctx.threads = 1


def require(condition, reason):
    _require(bool(condition), reason)


def endpoint(x, upper=True):
    require(x.is_finite(), "nonfinite bound")
    t = x.upper() if upper else x.lower()
    require(t.is_exact() and t.is_finite(), "bad endpoint")
    return t


def lo(x):
    return endpoint(x, False)


def up(x):
    return endpoint(x)


def maximum(seq):
    return max(up(t) for t in seq)


def real(x):
    require(type(x) is str or type(x) is int, "expected rational string or integer")
    t = parse_strict_ascii_fraction(x, "disk_scalar")
    return arb(t.numerator) / t.denominator


def complex_pair(x):
    require(type(x) is list and len(x) == 2, "expected [re,im]")
    return acb(real(x[0]), real(x[1]))


def add(*terms):
    a = [acb(0)] * max(len(t) for t in terms)
    for t in terms:
        for j, z in enumerate(t):
            a[j] += z
    return a


def scale(z, a):
    return [z * x for x in a]


def mul(a, b):
    c = [acb(0)] * (len(a) + len(b) - 1)
    for j, t in enumerate(a):
        if t == 0:
            continue
        for k, s in enumerate(b):
            v = t * s / 2
            c[j + k] += v
            c[abs(j - k)] += v
    return c


def profile(a):
    require(type(a) is list and 1 <= len(a) <= 40, "invalid monomials")
    p = [acb(0)]
    for t in reversed(a):
        p = mul([acb(0), acb(1)], p)
        p[0] += real(t)
    return p[:-1]


def derivative(a):
    d = [acb(0)] * (len(a) + 1)
    for k in range(len(a) - 2, -1, -1):
        d[k] = 2 * (k + 1) * a[k + 1] + d[k + 2]
    d[0] /= 2
    return d[: max(1, len(a) - 1)]


def qpoly(a):
    d = derivative(a)
    return add(scale(16, d), mul([acb(8), acb(8)], derivative(d)))


def G(a, m):
    """Solve P_m g = a, including the exact Dirichlet constant."""
    b = m + 1
    s = acb(0)
    g = [acb(0)] * (len(a) + 1)
    for k in range(len(a) - 1, -1, -1):
        p = (a[k] / 8 - (s if k else s / 2)) / (k + b)
        s = ((b - k) * s + k * a[k] / 4) / (k + b)
        g[k + 1] += p / (2 * (k + 1)) if k else p
        if k >= 2:
            g[k - 1] -= p / (2 * (k - 1))
    g[0] = -sum(g[1:])
    return g


def reconstruct(w, m, wall):
    h = G(w, m)
    f = G(h, m)
    d = sum(k * k * z for k, z in enumerate(f))
    k0 = 8 * (m + 1) * d / m if wall == "stressfree" else -8 * (m + 1) * d
    h[0] += k0
    f[0] -= k0 / (8 * (m + 1))
    f[1] += k0 / (8 * (m + 1))
    return h, f


def tail(n, m, rho):
    b = m + 1
    require(type(n) is int and type(m) is int and n >= b + 1, "tail starts too early")
    return up(
        2
        * (
            rho / 16
            + arb(1) / 8
            + arb(n) / (16 * (n - 1))
            + arb(2 * b - 1) / (4 * (2 * b - 2))
        )
        / (n * n)
    )


def unit(n):
    return [acb(0)] * n + [acb(1)]


def norm(a, rho, start=0):
    return up(sum((z.abs_upper() * rho**k for k, z in enumerate(a) if k >= start), arb(0)))


def lower_norm(a, rho):
    return lo(sum((z.abs_lower() * rho**k for k, z in enumerate(a)), arb(0)))


class Disk:
    def __init__(self, c):
        self.m = m = c["m"]
        require(type(m) is int and 2 <= m <= 32, "invalid m")
        self.wall = c["wall"]
        require(type(self.wall) is str and self.wall in ("stressfree", "noslip"), "invalid wall")
        self.nu, self.eta = map(real, (c["nu"], c["eta"]))
        self.rho, self.theta, self.alpha = map(real, (c["rho"], c["theta"], c["alpha"]))
        require(
            all(lo(x) > 0 for x in (self.nu, self.eta, self.theta, self.alpha)) and lo(self.rho) > 1,
            "need positive parameters and rho > 1",
        )
        self.O = profile(c["Omega"])
        self.B = profile(c["B"])
        self.qO, self.qB = map(qpoly, (self.O, self.B))
        self.i = acb(0, m)
        self.tear = all(parse_strict_ascii_fraction(z, "Omega") == 0 for z in c["Omega"])
        self.ell = acb(0, -1) if self.tear else acb(1)

    def column(self, n, is_y, lam, tangent=False):
        """Compact part of H^{-1}F. Tangent selects its lambda coefficient."""
        L = [acb(1)] if tangent else add([lam], scale(self.i, self.O))
        if is_y:
            g = G(unit(n), self.m)
            v = scale(-1 / self.eta, mul(L, g))
            u = [acb(0)] if tangent else scale(-self.i, mul(self.qB, g))
        else:
            h, f = reconstruct(unit(n), self.m, self.wall)
            v = [acb(0)] if tangent else scale(self.i / self.eta, mul(self.B, f))
            u = scale(-1, mul(L, h))
            if not tangent:
                u = add(u, scale(self.i, mul(self.qO, f)))
        return scale(1 / self.nu, add(u, scale(-self.i, mul(self.B, v)))), v

    def constants(self, M):
        m, r = self.m, self.rho
        n0 = max(m + 2, 12)
        g0 = maximum([tail(n0, m, r)] + [norm(G(unit(j), m), r) / r**j for j in range(n0)])
        t = tail(M, m, r)
        k = up(t / r**M)
        h = up(t + k)
        l = M // 2
        f = up((tail(l, m, r) + g0 * r ** (l - M)) * t + g0 * k)
        return g0, t, h, f

    def far(self, M, lam, A):
        g0, t, h, f = self.constants(M)
        m, r, th = self.m, self.rho, self.theta
        b, qo, qb = [norm(a, r) for a in (self.B, self.qO, self.qB)]
        L = norm(add([lam], scale(self.i, self.O)), r)

        def budget(first, second):
            v = up(second / self.eta)
            u = up((first + m * b * v) / self.nu)
            return up(th * u + v)

        w = up(budget(L * h + m * qo * f, m * b * f) / th)
        y = budget(m * qb * t, L * t)
        g1 = maximum([tail(m + 2, m, arb(1))] + [norm(G(unit(j), m), arb(1)) for j in range(m + 2)])
        fw = up(budget(2 * t * L + m * qo * 2 * t * g1, m * b * 2 * t * g1) / th)
        fy = y
        penalty = up(A * r ** (self.N - 1 - M))
        return up(w + penalty * fw), up(y + penalty * fy), g0


def finite_column(pair, N):
    return [acb(0)] + [z for a in pair for z in (a + [acb(0)] * N)[:N]]


def weighted(a, weights):
    require(len(a) == len(weights), "column length")
    return up(sum(z.abs_upper() * q for z, q in zip(a, weights)))


def matnorm(D, w):
    return maximum(weighted(a, w) / q for a, q in zip(D.transpose().tolist(), w))


def verify(c):
    ctx.dps = 80
    keys = "m wall nu eta rho theta alpha Omega B M index lambda w y radius".split()
    require(type(c) is dict and set(c) == set(keys), "unexpected or missing input key")
    d = Disk(c)
    require(type(c["w"]) is list and type(c["y"]) is list, "w and y must be lists")
    d.N = N = len(c["w"])
    M, j = c["M"], c["index"]
    require(
        type(j) is int
        and type(M) is int
        and 0 <= j < N
        and 8 <= N < M <= 1500
        and M // 2 >= d.m + 2
        and len(c["y"]) == N,
        "invalid split or dimensions",
    )
    r = real(c["radius"])
    require(lo(r) > 0, "nonpositive radius")
    w, y = [[complex_pair(z) for z in c[k]] for k in ("w", "y")]
    lam = complex_pair(c["lambda"])
    if d.tear:
        require(
            lam.imag == 0 and all(z.real == 0 for z in w) and all(z.imag == 0 for z in y),
            "pure magnetic center must respect conjugation symmetry",
        )
    rho, th, alpha = d.rho, d.theta, d.alpha
    weights = [alpha] + [t * rho**n for t in (th, arb(1)) for n in range(N)]

    def spill(pair):
        return up(th * norm(pair[0], rho, N) + norm(pair[1], rho, N))

    cols = []
    F = ([*w], [*y])
    D = ([acb(0)], [acb(0)])
    finite_spill = []
    for is_y, vec in enumerate((w, y)):
        for n, z in enumerate(vec):
            pair = d.column(n, is_y, lam)
            tang = d.column(n, is_y, lam, True)
            F = tuple(add(a, scale(z, b)) for a, b in zip(F, pair))
            D = tuple(add(a, scale(z, b)) for a, b in zip(D, tang))
            col = finite_column(pair, N)
            col[1 + len(cols)] += 1
            if not is_y and n == j:
                col[0] = d.ell
            cols.append(col)
            finite_spill.append(up(spill(pair) / weights[len(cols)]))
    J = acb_mat([finite_column(D, N)] + cols).transpose()
    A = J.inv().mid()
    Id = acb_mat(2 * N + 1, 2 * N + 1)
    for n in range(2 * N + 1):
        Id[n, n] = 1
    Z0 = matnorm(Id - A * J, weights)
    An = matnorm(A, weights)
    rhs = finite_column(F, N)
    rhs[0] = d.ell * w[j] - 1
    Y = up(weighted((A * acb_mat([rhs]).transpose()).entries(), weights) + spill(F))
    Zft = maximum(finite_spill + [spill(D) / alpha])
    near = []
    for is_y, t in enumerate((th, arb(1))):
        pairs = [d.column(n, is_y, lam) for n in range(N, M)]
        mat = acb_mat([finite_column(p, N) for p in pairs]).transpose()
        out = (A * mat).transpose().tolist()
        near.append(
            maximum((weighted(a, weights) + spill(p)) / (t * rho**n) for n, (a, p) in enumerate(zip(out, pairs), N))
        )
    fw, fy, g0 = d.far(M, lam, An)
    Z1 = maximum([Zft, *near, fw, fy])
    b = norm(d.B, rho)
    C = maximum([2 * g0 / d.nu, (1 + th * d.m * b / d.nu) * g0 / d.eta])
    Z2 = up(2 * maximum([An, arb(1)]) * C / alpha)
    kappa = up(Z0 + Z1 + r * Z2)
    p = up(Y + (kappa - 1) * r)
    rl = up(r / alpha)
    left, right = lo(lam.real - rl), up(lam.real + rl)
    il, ir = (arb(0), arb(0)) if d.tear else (lo(lam.imag - rl), up(lam.imag + rl))
    h, f = reconstruct(w, d.m, d.wall)
    g = G(y, d.m)
    rf, rg = up(2 * g0 * g0 * r / th), up(g0 * r)
    fl, gl = lo(lower_norm(f, rho) - rf), lo(lower_norm(g, rho) - rg)
    checks = dict(
        Z0_lt_1=bool(Z0 < 1),
        Z1_positive=bool(Z1 > 0),
        Z0_plus_Z1_lt_1=bool(up(Z0 + Z1) < 1),
        p_negative=bool(p < 0),
        kappa_lt_1=bool(kappa < 1),
        growth_positive=bool(left > 0),
        phi_nonzero=bool(fl > 0),
        a_nonzero=bool(gl > 0),
    )
    bounds = dict(
        Y0=Y,
        Z0=Z0,
        Z1=Z1,
        finite_spill=Zft,
        near_w=near[0],
        near_y=near[1],
        far_w=fw,
        far_y=fy,
        A_norm=An,
        G_norm=g0,
        Z2=Z2,
        kappa=kappa,
        p=p,
        lambda_radius=rl,
        re_lo=left,
        re_hi=right,
        im_lo=il,
        im_hi=ir,
        f_radius=rf,
        g_radius=rg,
        f_lower=fl,
        g_lower=gl,
    )
    require(all(t.is_exact() and t.is_finite() for t in bounds.values()), "endpoint audit")
    return dict(
        verdict="VERIFIED_PASS" if all(checks.values()) else "REJECTED",
        checks=checks,
        N=N,
        M=M,
        dps=ctx.dps,
        pure_real_symmetry=d.tear,
        bounds={k: str(t) for k, t in bounds.items()},
        exact_endpoints={k: str(t.fmpq()) for k, t in bounds.items()},
    )


def checked(c):
    try:
        return verify(c)
    except Exception as e:
        return dict(verdict="REJECTED", reason=str(e))


def verify_file(path):
    try:
        cert = load_strict_json_file(Path(path), float_mode="float", require_trailing_lf=True)
        return checked(cert)
    except Exception as e:
        return dict(verdict="REJECTED", reason=str(e))


def selftest() -> int:
    base_path = REPO_ROOT / "certs" / "disk" / "shear_stressfree.json"
    base = load_strict_json_file(base_path, float_mode="float", require_trailing_lf=True)
    require(checked(deepcopy(base))["verdict"] == "VERIFIED_PASS", "disk baseline failed")

    bad_bool = deepcopy(base)
    bad_bool["m"] = True
    require(checked(bad_bool)["verdict"] == "REJECTED", "bool m not rejected")

    bad_float = deepcopy(base)
    bad_float["eta"] = 0.001
    require(checked(bad_float)["verdict"] == "REJECTED", "float eta not rejected")

    bad_tail = deepcopy(base)
    bad_tail["w"][-1] = ["1e-5", "0"]
    require(checked(bad_tail)["verdict"] == "REJECTED", "corrupt tail not rejected")

    for bad_raw in (b'\xef\xbb\xbf{"m":2}\n', b'{"m":2,"m":2}\n', b'{"m":2}'):
        rejected = False
        try:
            loads_strict_json(bad_raw, "disk_selftest", float_mode="float", require_trailing_lf=True)
        except ValueError:
            rejected = True
        require(rejected, "strict JSON rejection failed in disk selftest")

    print("DISK_MHD_VERIFIER SELFTEST PASS")
    return 0


if __name__ == "__main__":
    if sys.argv[1:] == ["--selftest"]:
        sys.exit(selftest())
    if len(sys.argv) != 2:
        print("Usage: disk_mhd_verifier.py <certificate.json> | --selftest", file=sys.stderr)
        sys.exit(2)
    result = verify_file(sys.argv[1])
    print(dumps_strict_json(result, indent=2))
    sys.exit(0 if result["verdict"] == "VERIFIED_PASS" else 1)
