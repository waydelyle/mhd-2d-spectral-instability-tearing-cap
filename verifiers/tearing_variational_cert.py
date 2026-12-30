#!/usr/bin/env python3
"""Arb variational certificates for Theorem 3a (purely magnetic resistive tearing on the disk).

Background ubar = 0, bbar = J_1(kappa r) e_theta on the unit disk, B = J_1(kappa r)/r.
If Q_lam[a,psi] = |grad a|^2 - kappa^2 |a|^2
   + (kappa^2 + lam/eta) ( |a - B psi|^2 + (eta/m^2)( lam |grad psi|^2 + nu |Lap psi|^2 ) ) < 0
for one pair a in H^1_0, psi in H^2_0 of angular mode m, there is a real eigenvalue
lambda* > lam (paper/COMPLETE_PROOFS.md, Theorem 3a). Here a = r^m A(s), psi = r^m F(s), s = r^2.

Safety invariants enforced:
 1. The ratio condition behind the Bessel remainder is asserted: (kappa/2)^2/((NT+1)(NT+2)) < 1/2.
 2. Trial pairs are exact dyadic rationals (fmpq polynomials). A(1) = F(1) = F'(1) = 0 is
    asserted in exact rational arithmetic before any ball arithmetic.
 3. No != comparison and no builtin max/min on balls (verified by AST self-check).
 4. A verdict requires a finite ball with q < 0. Undecided comparisons count as failure.
 5. --check re-verifies the archived JSON trial pairs using only python-flint and stdlib.

Usage: tearing_variational_cert.py --check   verify saved trial pairs in certs/tearing/tearing_certs.json
       tearing_variational_cert.py           regenerate trial pairs and re-verify
"""
import ast
import json
import os
import sys
from fractions import Fraction
from pathlib import Path

import flint
from flint import arb, arb_poly, fmpq, fmpq_poly

flint.ctx.dps = 60
m, KAP, NT = 2, 7, 60
REPO_ROOT = Path(__file__).resolve().parent.parent
OUT = str(REPO_ROOT / "certs" / "tearing" / "tearing_certs.json")
PAIRS = (("1e-2", "1e-2"), ("3e-3", "3e-3"), ("1e-3", "1e-3"), ("1e-4", "1e-4"), ("1e-5", "1e-3"))
PRODUCTS = ("2.5e-5", "3e-5", "3.4e-5", "3.6e-5", "4e-5", "5e-5")
HEADLINE = {("3e-3", "3e-3"), ("1e-3", "1e-3"), ("1e-4", "1e-4"), ("1e-5", "1e-3"), ("4e-5", "1")}


def self_audit():
    """Fail if this file contains a != comparison or a builtin max/min call."""
    with open(os.path.abspath(__file__)) as h:
        tree = ast.parse(h.read())
    for n in ast.walk(tree):
        if isinstance(n, ast.Compare) and any(isinstance(o, ast.NotEq) for o in n.ops):
            raise AssertionError("!= at line %d" % n.lineno)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("max", "min"):
            raise AssertionError("max/min at line %d" % n.lineno)
    assert not (arb(0, 1) == 0) and (arb(0) == 0)


def rat(s):
    f = Fraction(s)
    return fmpq(f.numerator, f.denominator)


def ball(q):
    return arb(q)


kap = arb(KAP)
_cs, _t = [], kap / 2
for _n in range(NT):
    _cs.append(_t)
    _t = -_t * (kap / 2) ** 2 / ((_n + 1) * (_n + 2))
Bp = arb_poly(_cs)
RATIO = (kap / 2) ** 2 / ((NT + 1) * (NT + 2))
if not (RATIO < arb(1) / 2):
    raise AssertionError("Bessel remainder: ratio condition not verified")
Berr = 2 * abs(_t)


def P(g):
    d = g.derivative()
    return arb_poly([0, 4]) * d.derivative() + 4 * (m + 1) * d


def I(g):
    return sum((g[i] / (2 * (i + m + 1)) for i in range(len(g))), arb(0))


def Q(Aq, Fq, nu, eta, lam):
    one = fmpq(1)
    if not (Aq(one) == 0 and Fq(one) == 0 and Fq.derivative()(one) == 0):
        raise AssertionError("trial pair violates the boundary conditions")
    A, G = arb_poly(Aq), arb_poly(Fq)
    nu, eta, lam = ball(nu), ball(eta), ball(lam)
    K = kap ** 2 + lam / eta
    d = A - Bp * G
    a2 = I(A * A)
    dist = I(d * d).sqrt() + Berr * I(G * G).sqrt()
    PG = P(G)
    q = -I(A * P(A)) - kap ** 2 * a2 + K * (dist ** 2 + eta / m ** 2 * (-lam * I(G * PG) + nu * I(PG * PG)))
    return q, a2


def certified(q):
    return bool(q.is_finite() and q < 0)


def seeds(nu, eta, na=12, nf=14):
    """Double precision Galerkin seed finder (untrusted; output verified in Arb)."""
    import numpy as np
    import scipy.linalg as sl
    from numpy.polynomial import Legendre, Polynomial
    x, w = np.polynomial.legendre.leggauss(80)
    s = (x + 1) / 2
    W = w / 4 * s ** m
    b1 = Polynomial([1, -1])

    def basis(k, bc):
        return (b1 ** bc) * Legendre.basis(k, domain=[0, 1]).convert(kind=Polynomial)

    def Pf(p):
        return Polynomial([0, 4]) * p.deriv(2) + 4 * (m + 1) * p.deriv()
    a_, f_ = [basis(k, 1) for k in range(na)], [basis(k, 2) for k in range(nf)]

    def ev(L):
        return np.array([p(s) for p in L])
    a, Pa, f, PF = ev(a_), ev([Pf(p) for p in a_]), ev(f_), ev([Pf(p) for p in f_])
    Bn = np.array([float(Bp(arb(float(v))).mid()) for v in s])
    k2 = float(KAP) ** 2

    def ip(u, v):
        return (u * W) @ v.T
    M = ip(a, a)

    def form(l):
        K = k2 + l / eta
        aa = -(ip(a, Pa) + ip(Pa, a)) / 2 - k2 * M + K * M
        af = -K * ip(a, Bn * f)
        ff = K * (ip(Bn * f, Bn * f) + eta / m ** 2 * (-l * (ip(f, PF) + ip(PF, f)) / 2 + nu * ip(PF, PF)))
        X = np.linalg.solve(ff, af.T)
        val, vec = sl.eigh(aa - af @ X, M)
        return val[0], vec[:, 0], -X @ vec[:, 0]
    if form(0.0)[0] >= 0:
        return None
    lo, hi = 0.0, 20.0
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if form(mid)[0] < 0 else (lo, mid)
    _, ca, cf = form(0.98 * lo)
    A = sum(c * p for c, p in zip(ca, a_))
    G = sum(c * p for c, p in zip(cf, f_))
    qa, qf = Polynomial(A.coef) // b1, Polynomial(G.coef) // (b1 ** 2)

    def exact(p):
        return fmpq_poly([fmpq(*float(c).as_integer_ratio()) for c in p.coef])
    e = fmpq_poly([1, -1])
    return lo, e * exact(qa), e * e * exact(qf)


def enc(p):
    return ["%s/%s" % (c.p, c.q) for c in p.coeffs()]


def report(rec):
    Aq, Fq = (fmpq_poly([rat(c) for c in rec[k]]) for k in ("A", "F"))
    exact = all(arb(c).rad() == 0 for p in (Aq, Fq) for c in p.coeffs())
    q, a2 = Q(Aq, Fq, rat(rec["nu"]), rat(rec["eta"]), rat(rec["lam"]))
    ok = certified(q)
    if rec["kind"] == "pair":
        head = "nu=%s eta=%s: lambda* > %s" % (rec["nu"], rec["eta"], rec["lam"])
    else:
        head = "ALL nu,eta>0 with nu*eta <= %s: lambda* > 0" % rec["nu"]
    print("%-52s Q/|a|^2 = %s  zero-radius input: %s  %s" %
          (head, (q / a2).str(16), exact, "CERTIFIED" if ok else "NOT CERTIFIED"), flush=True)
    return ok


def main():
    self_audit()
    print("self check: no != comparison, no max/min; ratio %s < 1/2 asserted; Berr %s" % (RATIO.str(5), Berr.str(5)))
    recs = []
    if sys.argv[1:] == ["--check"]:
        with open(OUT) as h:
            recs = json.load(h)["certificates"]
    else:
        for nus, etas in PAIRS:
            r = seeds(float(nus), float(etas))
            if r is None:
                print("nu=%s eta=%s: Galerkin form nonnegative at lam=0, no claim" % (nus, etas))
                continue
            recs.append(dict(kind="pair", nu=nus, eta=etas, lam="%.6f" % (0.98 * r[0]), A=enc(r[1]), F=enc(r[2])))
        for ps in PRODUCTS:
            r = seeds(float(ps), 1.0)
            if r is None:
                print("nu*eta = %s: Galerkin form nonnegative at lam=0, no claim" % ps)
                continue
            recs.append(dict(kind="region", nu=ps, eta="1", lam="0", A=enc(r[1]), F=enc(r[2])))
    good = [(r["nu"], r["eta"]) for r in recs if report(r)]
    head = [k for k in HEADLINE if k in good]
    print("certified %d of %d trial pairs; headline certificates %d of 5" % (len(good), len(recs), len(head)))
    ok = len(good) == len(recs) and len(head) == 5
    if ok and not sys.argv[1:]:
        with open(OUT, "w") as h:
            json.dump(dict(m=m, kappa=KAP, note="a = r^2 A(r^2), psi = r^2 F(r^2), exact dyadic coefficients, ascending in s", certificates=recs), h, indent=0)
    print("TEARING VERIFICATION", "PASS" if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
