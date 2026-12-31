#!/usr/bin/env python3
"""Arb variational certificates for Theorem 3a (purely magnetic resistive tearing on the disk).

Background ubar = 0, bbar = J_1(kappa r) e_theta on the unit disk, B = J_1(kappa r)/r.
If Q_lam[a,psi] = |grad a|^2 - kappa^2 |a|^2
   + (kappa^2 + lam/eta) ( |a - B psi|^2 + (eta/m^2)( lam |grad psi|^2 + nu |Lap psi|^2 ) ) < 0
for one pair a in H^1_0, psi in H^2_0 of angular mode m, there is a real eigenvalue
lambda* > lam (paper/COMPLETE_PROOFS.md, Theorem 3a). Here a = r^m A(s), psi = r^m F(s), s = r^2.

Safety invariants enforced:
 1. The ratio condition behind the Bessel remainder is enforced: (kappa/2)^2/((NT+1)(NT+2)) < 1/2.
 2. Trial pairs are exact dyadic rationals (fmpq polynomials). A(1) = F(1) = F'(1) = 0 is
    enforced in exact rational arithmetic before any ball arithmetic.
 3. No != comparison, no builtin max/min, no ast.Assert, no debug flag checks, and no
    splitlines calls (verified by AST self-check).
 4. A verdict requires a finite ball with q < 0. Undecided comparisons count as failure.
 5. Default and --check modes are strictly read-only and verify the archived JSON trial pairs
    plus post-semantic release integrity.

Usage: tearing_variational_cert.py [--check] [--repo-root PATH]
       tearing_variational_cert.py --selftest
"""

from __future__ import annotations

import ast
import os
import sys
from copy import deepcopy
from pathlib import Path

sys.dont_write_bytecode = True

_VERIFIERS_DIR = Path(__file__).resolve().parent
if str(_VERIFIERS_DIR) not in sys.path:
    sys.path.insert(0, str(_VERIFIERS_DIR))

import flint
from flint import arb, arb_poly, fmpq, fmpq_poly

from verify_all import (
    REPO_ROOT,
    _require,
    decode_strict_utf8,
    load_repo_snapshot,
    loads_strict_json,
    parse_strict_ascii_fraction,
    read_regular_file_bytes,
    validate_release_integrity,
)

flint.ctx.dps = 60
m, KAP, NT = 2, 7, 60
OUT = str(REPO_ROOT / "certs" / "tearing" / "tearing_certs.json")
PAIRS = (("1e-2", "1e-2"), ("3e-3", "3e-3"), ("1e-3", "1e-3"), ("1e-4", "1e-4"), ("1e-5", "1e-3"))
PRODUCTS = ("2.5e-5", "3e-5", "3.4e-5", "3.6e-5", "4e-5", "5e-5")
HEADLINE = {("3e-3", "3e-3"), ("1e-3", "1e-3"), ("1e-4", "1e-4"), ("1e-5", "1e-3"), ("4e-5", "1")}


def self_audit():
    """Fail if this file contains !=, builtin max/min, ast.Assert, debug checks, or splitlines."""
    raw = read_regular_file_bytes(Path(os.path.abspath(__file__)))
    src = decode_strict_utf8(raw, "verifiers/tearing_variational_cert.py", require_trailing_lf=True)
    tree = ast.parse(src)
    banned_name = "__" + "debug__"
    banned_attr = "split" + "lines"
    for n in ast.walk(tree):
        if isinstance(n, ast.Assert):
            raise ValueError("ast.Assert at line %d" % n.lineno)
        if isinstance(n, ast.Name) and n.id == banned_name:
            raise ValueError("debug flag check at line %d" % n.lineno)
        if isinstance(n, ast.Attribute) and n.attr == banned_attr:
            raise ValueError("splitlines call at line %d" % n.lineno)
        if isinstance(n, ast.Compare) and any(isinstance(o, ast.NotEq) for o in n.ops):
            raise ValueError("!= at line %d" % n.lineno)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("max", "min"):
            raise ValueError("max/min at line %d" % n.lineno)
    _require(not (arb(0, 1) == 0) and bool(arb(0) == 0), "Arb zero-ball check failed")


def rat(s):
    f = parse_strict_ascii_fraction(s, "tearing_scalar")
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
_require(bool(RATIO < arb(1) / 2), "Bessel remainder: ratio condition not verified")
Berr = 2 * abs(_t)


def P(g):
    d = g.derivative()
    return arb_poly([0, 4]) * d.derivative() + 4 * (m + 1) * d


def I(g):
    return sum((g[i] / (2 * (i + m + 1)) for i in range(len(g))), arb(0))


def Q(Aq, Fq, nu, eta, lam):
    one = fmpq(1)
    _require(
        bool(Aq(one) == 0 and Fq(one) == 0 and Fq.derivative()(one) == 0),
        "trial pair violates the boundary conditions",
    )
    _require(bool(nu > 0 and eta > 0 and lam >= 0), "tearing parameters must satisfy nu>0, eta>0, lam>=0")
    A, G = arb_poly(Aq), arb_poly(Fq)
    nu_b, eta_b, lam_b = ball(nu), ball(eta), ball(lam)
    K = kap ** 2 + lam_b / eta_b
    d = A - Bp * G
    a2 = I(A * A)
    dist = I(d * d).sqrt() + Berr * I(G * G).sqrt()
    PG = P(G)
    q = -I(A * P(A)) - kap ** 2 * a2 + K * (dist ** 2 + eta_b / m ** 2 * (-lam_b * I(G * PG) + nu_b * I(PG * PG)))
    return q, a2


def certified(q):
    return bool(q.is_finite() and q < 0)


def validate_tearing_doc(doc):
    _require(type(doc) is dict, "tearing certificate document must be a JSON object")
    _require(set(doc) == {"m", "kappa", "note", "certificates"}, "unexpected keys in tearing_certs.json")
    _require(type(doc["m"]) is int and doc["m"] == m, "tearing_certs.json m mismatch")
    _require(type(doc["kappa"]) is int and doc["kappa"] == KAP, "tearing_certs.json kappa mismatch")
    _require(type(doc["note"]) is str and len(doc["note"]) > 0, "tearing_certs.json note invalid")
    recs = doc["certificates"]
    _require(type(recs) is list and len(recs) == 9, "tearing_certs.json must contain 9 records")
    for rec in recs:
        _require(type(rec) is dict and set(rec) == {"kind", "nu", "eta", "lam", "A", "F"}, "bad tearing record schema")
        _require(rec["kind"] in ("pair", "region"), "invalid tearing record kind")
        _require(type(rec["A"]) is list and len(rec["A"]) > 0, "invalid A polynomial")
        _require(type(rec["F"]) is list and len(rec["F"]) > 0, "invalid F polynomial")
    return recs


def report(rec):
    Aq, Fq = (fmpq_poly([rat(c) for c in rec[k]]) for k in ("A", "F"))
    exact = all(arb(c).rad() == 0 for p in (Aq, Fq) for c in p.coeffs())
    _require(exact, "tearing trial pair coefficients must be exact dyadic rationals")
    q, a2 = Q(Aq, Fq, rat(rec["nu"]), rat(rec["eta"]), rat(rec["lam"]))
    ok = certified(q)
    if rec["kind"] == "pair":
        head = "nu=%s eta=%s: lambda* > %s" % (rec["nu"], rec["eta"], rec["lam"])
    else:
        head = "ALL nu,eta>0 with nu*eta <= %s: lambda* > 0" % rec["nu"]
    print(
        "%-52s Q/|a|^2 = %s  zero-radius input: %s  %s"
        % (head, (q / a2).str(16), exact, "CERTIFIED" if ok else "NOT CERTIFIED"),
        flush=True,
    )
    return ok


def selftest(repo_root: Path = REPO_ROOT) -> int:
    self_audit()
    snapshot = load_repo_snapshot(repo_root)
    doc = loads_strict_json(
        snapshot.get_bytes("certs/tearing/tearing_certs.json"),
        "certs/tearing/tearing_certs.json",
        float_mode="reject",
        require_trailing_lf=False,
    )
    recs = validate_tearing_doc(doc)

    # Pre-validate baseline passes
    rec = deepcopy(recs[1])
    Aq = fmpq_poly([rat(c) for c in rec["A"]])
    Fq = fmpq_poly([rat(c) for c in rec["F"]])
    q_ok, _ = Q(Aq, Fq, rat(rec["nu"]), rat(rec["eta"]), rat(rec["lam"]))
    _require(certified(q_ok), "tearing selftest baseline failed")

    # Negative control 1: boundary condition violation
    Fq_bad = fmpq_poly([rat("1")] + [rat(c) for c in rec["F"][1:]])
    raised = False
    try:
        Q(Aq, Fq_bad, rat(rec["nu"]), rat(rec["eta"]), rat(rec["lam"]))
    except ValueError:
        raised = True
    _require(raised, "tearing BC violation control not rejected")

    # Negative control 2: excessive growth rate
    q_bad, _ = Q(Aq, Fq, rat(rec["nu"]), rat(rec["eta"]), rat("0.5"))
    _require(not certified(q_bad), "tearing excessive-lambda control not rejected")

    validate_release_integrity(snapshot)
    print("TEARING_VARIATIONAL_CERT SELFTEST PASS")
    return 0


def _parse_cli(argv: list[str]) -> tuple[Path, bool]:
    repo_root = REPO_ROOT
    do_selftest = False
    i = 0
    while i < len(argv):
        arg = argv[i]
        if arg == "--check":
            i += 1
        elif arg == "--selftest":
            do_selftest = True
            i += 1
        elif arg == "--repo-root":
            _require(i + 1 < len(argv), "--repo-root requires a path")
            repo_root = Path(argv[i + 1])
            i += 2
        else:
            raise ValueError("Unknown argument: %s" % (arg,))
    return repo_root, do_selftest


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    repo_root, do_selftest = _parse_cli(args)
    if do_selftest:
        return selftest(repo_root)

    self_audit()
    print(
        "self check: no != comparison, no max/min, no assert; ratio %s < 1/2 enforced; Berr %s"
        % (RATIO.str(5), Berr.str(5))
    )
    snapshot = load_repo_snapshot(repo_root)
    doc = loads_strict_json(
        snapshot.get_bytes("certs/tearing/tearing_certs.json"),
        "certs/tearing/tearing_certs.json",
        float_mode="reject",
        require_trailing_lf=False,
    )
    recs = validate_tearing_doc(doc)
    good = [(r["nu"], r["eta"]) for r in recs if report(r)]
    head = [k for k in HEADLINE if k in good]
    print("certified %d of %d trial pairs; headline certificates %d of 5" % (len(good), len(recs), len(head)))
    ok = len(good) == len(recs) and len(head) == 5
    _require(ok, "tearing verification failed")
    validate_release_integrity(snapshot)
    print("TEARING VERIFICATION PASS")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print("TEARING VERIFICATION FAILED: %s" % (exc,), file=sys.stderr)
        sys.exit(1)
