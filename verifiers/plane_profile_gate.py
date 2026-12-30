#!/usr/bin/env python3
"""Exact rational profile gate for whole-plane 2D Ideal MHD certificates.

Whole-plane background ubar = r Omega e_theta, bbar = r B e_theta, x = (r^2-1)/(r^2+1),
Omega and B real polynomials in x. Since 1-x = 2/(1+r^2), a zero of exact order k at x = 1
gives |r F| ~ r^(1-2k) at infinity, so r F is in L^2(R^2) if and only if k >= 2.

Checks:
 G1  m is a JSON integer >= 2 (no truncation, no bool).
 G2  FINITE ENERGY: F(1) = F'(1) = 0 for F = Omega and F = B, i.e. k_1 >= 2 for both.
 G3  Hypothesis (H) of Lemma 2: B has no zero in (-1,1) (exact Sturm count) and, if
     B(-1) = 0, then Omega(-1) = 0.
 G4  B is not identically zero.
Theorem 1 needs G1 and G2. Theorem 2 needs G1, G2, G3 and G4.

Usage: plane_profile_gate.py cert.json ...     exit 0 iff every file passes G1 and G2
       plane_profile_gate.py --selftest        hostile and format tests
"""
import json
import sys
from fractions import Fraction as F


class GateError(ValueError):
    pass


def real(v):
    if isinstance(v, bool):
        raise GateError("bool coefficient")
    if isinstance(v, int):
        return F(v)
    if isinstance(v, (str, float)):
        try:
            return F(v if isinstance(v, str) else repr(v))
        except (ValueError, ZeroDivisionError) as e:
            raise GateError("not an exact rational: %r" % (v,)) from e
    if isinstance(v, (list, tuple)) and len(v) == 2:
        q = real(v[1])
        if q == 0:
            raise GateError("zero denominator")
        return real(v[0]) / q
    raise GateError("unsupported scalar %r" % (v,))


def coef(v):
    if isinstance(v, dict):
        if set(v) != {"re", "im"}:
            raise GateError("bad complex dict")
        re, im = real(v["re"]), real(v["im"])
    elif isinstance(v, (list, tuple)) and len(v) == 2 and not isinstance(v[0], int):
        re, im = real(v[0]), real(v[1])
    else:
        return real(v)
    if im != 0:
        raise GateError("profile coefficient is not real")
    return re


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def ev(p, x):
    s = F(0)
    for c in reversed(p):
        s = s * x + c
    return s


def deriv(p):
    return trim([i * c for i, c in enumerate(p)][1:])


def cheb_to_mono(c):
    out, a, b = [F(0)] * max(len(c), 1), [F(1)], [F(0), F(1)]
    for n, cn in enumerate(c):
        for i, t in enumerate(a):
            out[i] += cn * t
        nxt = [F(0)] + [2 * t for t in b]
        for i, t in enumerate(a):
            nxt[i] -= t
        a, b = b, nxt
    return out


def profile(raw, basis):
    c = [coef(v) for v in raw]
    if basis == "chebyshev_T":
        c = cheb_to_mono(c)
    elif basis != "monomial":
        raise GateError("unknown profile_basis %r" % (basis,))
    return trim(c)


def order_at(p, r):
    """(exact order of the zero of p at r, quotient); order None for p = 0."""
    if not p:
        return None, p
    k = 0
    while ev(p, r) == 0:
        q, c = [F(0)] * (len(p) - 1), F(0)
        for i in range(len(p) - 1, 0, -1):
            c = p[i] + c * r
            q[i - 1] = c
        p, k = q, k + 1
    return k, p


def rem(a, b):
    a = trim(a)
    while len(a) >= len(b):
        f, s = a[-1] / b[-1], len(a) - len(b)
        a = trim([x - f * b[i - s] if i >= s else x for i, x in enumerate(a[:-1])])
    return a


def roots_between(p, a, b):
    """Number of distinct real roots in (a,b), p(a) and p(b) nonzero (Sturm's theorem)."""
    seq = [p, deriv(p)]
    while seq[-1]:
        seq.append([-c for c in rem(seq[-2], seq[-1])])
    seq.pop()

    def changes(x):
        s = [v for v in (ev(q, x) for q in seq) if v != 0]
        return sum((u > 0) != (v > 0) for u, v in zip(s, s[1:]))
    return changes(a) - changes(b)


def gate(cert):
    basis = cert.get("profile_basis", "monomial")
    O, B = profile(cert["omega_poly"], basis), profile(cert["b_poly"], basis)
    m, one = cert["m"], F(1)
    double = {n: ev(p, one) == 0 and ev(deriv(p), one) == 0 for n, p in (("Omega", O), ("B", B))}
    kO, kB = order_at(O, one)[0], order_at(B, one)[0]
    for n, k in (("Omega", kO), ("B", kB)):
        assert double[n] == (k is None or k >= 2)
    out = {"G1_m": isinstance(m, int) and not isinstance(m, bool) and m >= 2,
           "G2_finite_energy": double["Omega"] and double["B"],
           "k1_Omega": kO, "k1_B": kB,
           "u_decay_exponent_r^-": None if kO is None else 2 * kO - 1,
           "b_decay_exponent_r^-": None if kB is None else 2 * kB - 1,
           "G4_B_nonzero": bool(B)}
    if B:
        q = order_at(B, one)[1]
        k2, q = order_at(q, -one)
        out["G3_H"] = roots_between(q, -one, one) == 0 and (k2 == 0 or ev(O, -one) == 0)
    else:
        out["G3_H"] = None
    out["theorem1"] = out["G1_m"] and out["G2_finite_energy"]
    out["theorem2"] = out["theorem1"] and out["G4_B_nonzero"] and out["G3_H"] is True
    return out


def selftest():
    O6 = [1, 0, -6, 0, 15, 0, -20, 0, 15, 0, -6, 0, 1]
    B2 = ["0.1", "0", "-0.2", "0", "0.1"]
    bad = 0

    def t(name, cert, want1, want2=None):
        nonlocal bad
        try:
            g = gate(cert)
            got, info = (g["theorem1"], g["theorem2"]), "k1=(%s,%s) G3=%s" % (g["k1_Omega"], g["k1_B"], g["G3_H"])
        except GateError as e:
            got, info = ("error", "error"), str(e)
        ok = got[0] == want1 and (want2 is None or got[1] == want2)
        bad += not ok
        print("%-6s %-52s thm1=%-6s thm2=%-6s %s" % ("ok" if ok else "FAILED", name, got[0], got[1], info))

    def c(O, B, m=2, **k):
        return dict(m=m, omega_poly=O, b_poly=B, **k)
    print("-- infinite-energy hostile profiles, all must be rejected")
    t("Omega=1-x^2, B=0.1(1-x^2)", c([1, 0, -1], ["0.1", "0", "-0.1"]), False, False)
    t("Omega=1-x^2, B=0", c([1, 0, -1], ["0"]), False, False)
    t("Omega=1-x^2, B=0.1(1-x^2)^2", c([1, 0, -1], B2), False, False)
    t("Omega=(1-x^2)^6, B=0.1(1-x^2)", c(O6, ["0.1", "0", "-0.1"]), False, False)
    t("Omega=1-x^2 in chebyshev_T", c([["0.5", "0"], 0, ["-0.5", "0"]], ["0"], profile_basis="chebyshev_T"), False, False)
    t("Omega=1-x^2 in chebyshev_T, [1,2] ratios", c([[1, 2], 0, [-1, 2]], ["0"], profile_basis="chebyshev_T"), False, False)
    t("Omega=(1-x^2)^6+1/2", c([[3, 2]] + O6[1:], B2), False, False)
    t("Omega=(1-x^2)^6+1e-40", c(["1." + "0" * 39 + "1"] + O6[1:], B2), False, False)
    print("-- accepted formats, all must pass")
    t("decimal strings", c(O6, B2), True, True)
    t("list ratios", c(O6, [[1, 10], 0, [-1, 5], 0, [1, 10]]), True, True)
    t("JSON floats", c([float(v) for v in O6], [0.1, 0.0, -0.2, 0.0, 0.1]), True, True)
    t("re/im dicts with im = 0", c(O6, [{"re": v, "im": "0"} for v in B2]), True, True)
    ch6 = [[462, 2048], 0, [-792, 2048], 0, [495, 2048], 0, [-220, 2048], 0, [66, 2048], 0, [-12, 2048], 0, [1, 2048]]
    t("chebyshev_T with list ratios (same PC-2 profile)",
      c(ch6, [[3, 80], 0, [-1, 20], 0, [1, 80]], profile_basis="chebyshev_T"), True, True)
    assert cheb_to_mono([coef(v) for v in ch6]) == [F(v) for v in O6]
    print("-- hypothesis (H)")
    t("B=0.1x(1-x^2)^2, zero at x=0", c(O6, [0] + B2), True, False)
    t("B=(x-1/3)^2(1-x)^2, double interior zero", c(O6, [[1, 9], [-8, 9], [22, 9], [-8, 3], 1]), True, False)
    t("Omega=B=(1-x)^2, B(-1)=4 so no condition at r=0", c([1, -2, 1], [1, -2, 1]), True, True)
    t("B(-1)=0 but Omega(-1)=4", c([1, -2, 1], B2), True, False)
    print("-- malformed input")
    for n, v in (("NaN string", "nan"), ("inf float", float("inf")), ("ball string", "[0.1 +/- 1e-3]"),
                 ("bool", True), ("zero denominator", [1, 0]), ("complex dict", {"re": "1", "im": "1e-9"}),
                 ("complex 2-list", ["1", "0.5"])):
        t(n, c([v] + O6[1:], B2), "error")
    t("unknown basis", c(O6, B2, profile_basis="legendre"), "error")
    t("m = 2.7", c(O6, B2, m=2.7), False)
    t("m = true", c(O6, B2, m=True), False)
    t("m = 1", c(O6, B2, m=1), False)
    print("SELFTEST", "FAILED (%d)" % bad if bad else "PASS")
    return bad


if __name__ == "__main__":
    if sys.argv[1:] == ["--selftest"]:
        sys.exit(1 if selftest() else 0)
    fail = 0
    for f in sys.argv[1:]:
        name = f.split("/")[-1]
        try:
            with open(f) as h:
                g = gate(json.load(h))
            fail += not g["theorem1"]
            print("%-24s %-6s theorem2=%-5s %s" % (name, "PASS" if g["theorem1"] else "REJECT", g["theorem2"], g))
        except (GateError, KeyError, json.JSONDecodeError) as e:
            fail += 1
            print("%-24s REJECT %r" % (name, e))
    print("files %d, rejected %d" % (len(sys.argv) - 1, fail))
    sys.exit(1 if fail or len(sys.argv) == 1 else 0)
