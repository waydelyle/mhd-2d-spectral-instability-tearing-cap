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

from __future__ import annotations

import math
import re
import sys
from copy import deepcopy
from decimal import Decimal
from fractions import Fraction as F
from pathlib import Path

sys.dont_write_bytecode = True

_VERIFIERS_DIR = Path(__file__).resolve().parent
if str(_VERIFIERS_DIR) not in sys.path:
    sys.path.insert(0, str(_VERIFIERS_DIR))

from verify_all import load_strict_json_file, loads_strict_json

_ASCII_RATIONAL_RE = re.compile(
    r"[+-]?(?:[0-9]+/[0-9]+|(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?)",
    flags=re.ASCII,
)


class GateError(ValueError):
    pass


def _gate_require(cond: bool, msg: str) -> None:
    if not cond:
        raise GateError(msg)


def real(v):
    t = type(v)
    if t is bool:
        raise GateError("bool coefficient")
    if t is int:
        return F(v)
    if t is Decimal:
        _gate_require(v.is_finite(), "nonfinite Decimal coefficient")
        return F(v)
    if t is float:
        _gate_require(math.isfinite(v), "nonfinite float coefficient")
        return F(repr(v))
    if t is str:
        _gate_require(_ASCII_RATIONAL_RE.fullmatch(v) is not None, "not an exact rational: %r" % (v,))
        try:
            return F(v)
        except (ValueError, ZeroDivisionError) as e:
            raise GateError("not an exact rational: %r" % (v,)) from e
    if t in (list, tuple) and len(v) == 2:
        q = real(v[1])
        if q == 0:
            raise GateError("zero denominator")
        return real(v[0]) / q
    raise GateError("unsupported scalar %r" % (v,))


def coef(v):
    t = type(v)
    if t is dict:
        if set(v) != {"re", "im"}:
            raise GateError("bad complex dict")
        re_part, im_part = real(v["re"]), real(v["im"])
    elif t in (list, tuple) and len(v) == 2 and type(v[0]) is not int:
        re_part, im_part = real(v[0]), real(v[1])
    else:
        return real(v)
    if im_part != 0:
        raise GateError("profile coefficient is not real")
    return re_part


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
    for cn in c:
        for i, t in enumerate(a):
            out[i] += cn * t
        nxt = [F(0)] + [2 * t for t in b]
        for i, t in enumerate(a):
            nxt[i] -= t
        a, b = b, nxt
    return out


def profile(raw, basis):
    _gate_require(type(raw) is list and len(raw) > 0, "profile must be a nonempty list")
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
    _gate_require(type(cert) is dict, "certificate must be a JSON object")
    for req_key in ("m", "omega_poly", "b_poly"):
        _gate_require(req_key in cert, "missing key %r" % (req_key,))
    basis = cert.get("profile_basis", "monomial")
    O, B = profile(cert["omega_poly"], basis), profile(cert["b_poly"], basis)
    m, one = cert["m"], F(1)
    double = {n: ev(p, one) == 0 and ev(deriv(p), one) == 0 for n, p in (("Omega", O), ("B", B))}
    kO, kB = order_at(O, one)[0], order_at(B, one)[0]
    for n, k in (("Omega", kO), ("B", kB)):
        _gate_require(double[n] == (k is None or k >= 2), "order consistency failure for %s" % (n,))
    out = {
        "G1_m": type(m) is int and m >= 2,
        "G2_finite_energy": double["Omega"] and double["B"],
        "k1_Omega": kO,
        "k1_B": kB,
        "u_decay_exponent_r^-": None if kO is None else 2 * kO - 1,
        "b_decay_exponent_r^-": None if kB is None else 2 * kB - 1,
        "G4_B_nonzero": bool(B),
    }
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

    def c(O, B, m=2, **k):
        return dict(m=m, omega_poly=deepcopy(O), b_poly=deepcopy(B), **deepcopy(k))

    # Pre-validate clean baseline before negative controls
    base_g = gate(c(O6, B2))
    _gate_require(base_g["theorem1"] is True and base_g["theorem2"] is True, "baseline gate check failed")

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
    t(
        "chebyshev_T with list ratios (same PC-2 profile)",
        c(ch6, [[3, 80], 0, [-1, 20], 0, [1, 80]], profile_basis="chebyshev_T"),
        True,
        True,
    )
    _gate_require(cheb_to_mono([coef(v) for v in ch6]) == [F(v) for v in O6], "Chebyshev conversion mismatch")
    print("-- hypothesis (H)")
    t("B=0.1x(1-x^2)^2, zero at x=0", c(O6, [0] + B2), True, False)
    t("B=(x-1/3)^2(1-x)^2, double interior zero", c(O6, [[1, 9], [-8, 9], [22, 9], [-8, 3], 1]), True, False)
    t("Omega=B=(1-x)^2, B(-1)=4 so no condition at r=0", c([1, -2, 1], [1, -2, 1]), True, True)
    t("B(-1)=0 but Omega(-1)=4", c([1, -2, 1], B2), True, False)
    print("-- malformed input")
    for n, v in (
        ("NaN string", "nan"),
        ("inf float", float("inf")),
        ("ball string", "[0.1 +/- 1e-3]"),
        ("bool", True),
        ("zero denominator", [1, 0]),
        ("complex dict", {"re": "1", "im": "1e-9"}),
        ("complex 2-list", ["1", "0.5"]),
    ):
        t(n, c([v] + O6[1:], B2), "error")
    t("unknown basis", c(O6, B2, profile_basis="legendre"), "error")
    t("m = 2.7", c(O6, B2, m=2.7), False)
    t("m = true", c(O6, B2, m=True), False)
    t("m = 1", c(O6, B2, m=1), False)

    # Strict JSON loader checks
    for bad_raw in (b'\xef\xbb\xbf{"m":2}\n', b'{"m":2,"m":2}\n', b'{"m":-0}\n'):
        rejected = False
        try:
            loads_strict_json(bad_raw, "selftest", float_mode="decimal", require_trailing_lf=False)
        except ValueError:
            rejected = True
        bad += not rejected

    print("SELFTEST", "FAILED (%d)" % bad if bad else "PASS")
    return bad


if __name__ == "__main__":
    if sys.argv[1:] == ["--selftest"]:
        sys.exit(1 if selftest() else 0)
    fail = 0
    for f in sys.argv[1:]:
        name = Path(f).name
        try:
            cert = load_strict_json_file(Path(f), float_mode="decimal", require_trailing_lf=False)
            g = gate(cert)
            fail += not g["theorem1"]
            print("%-24s %-6s theorem2=%-5s %s" % (name, "PASS" if g["theorem1"] else "REJECT", g["theorem2"], g))
        except (OSError, ValueError, KeyError) as e:
            fail += 1
            print("%-24s REJECT %r" % (name, e))
    print("files %d, rejected %d" % (len(sys.argv) - 1, fail))
    sys.exit(1 if fail or len(sys.argv) == 1 else 0)
