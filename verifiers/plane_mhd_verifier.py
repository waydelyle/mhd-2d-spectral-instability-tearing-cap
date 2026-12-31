#!/usr/bin/env python3
"""
Whole-plane 2D Ideal MHD / Howard-Gupta computer-assisted proof verifier.

Strictly uses python-flint (arb/acb) ball arithmetic for all verification bounds.
The finite preconditioner is a dyadic midpoint from FLINT. Its quality is
verified by bounding I - A_F J_F. Optional inverse series seeds also use
FLINT and are checked against the full Chebyshev product.

Mathematical Formulation (2D Ideal MHD / 2D Euler Howard-Gupta Operator on R^2):
  Compactification: x = (r^2 - 1)/(r^2 + 1) in [-1, 1] (exact, zero domain cutoff).
  Displacement factorization: chi(r) = (1 - x^2)^(m/2) u(x), v = G_m u in l^1_nu(T).
  Elsasser factors: W_+(x; c) = Omega(x) + B(x) - c, W_-(x; c) = Omega(x) - B(x) - c.
  Logarithmic derivative: R(x; c) = W_+'(x)/W_+(x; c) + W_-'(x)/W_-(x; c).
  Exact infinite-dimensional eigenpair map on E = C x l^1_nu(T):
      F(c, v) = (<ell, v> - 1,  v + R(.; c) * T_m v) = 0,
  where T_m = B_m G_m^{-1} has exact closed-form upper Hessenberg action in T_n(x)
  and analytically proven tail norm ||T_m pi_{>=N}||_{l^1_nu -> l^1_nu} = O(1/N).

Scalars are JSON integers, exact decimal numbers or strings, p/q strings,
or [integer numerator, integer denominator]. A pair always means a ratio.
Complex values use {"re": scalar, "im": scalar}. In-memory floats, NaN,
infinities, duplicate keys, interval literals and undeclared options fail.
"""

from __future__ import annotations

import re
import sys
from copy import deepcopy
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple

sys.dont_write_bytecode = True

_VERIFIERS_DIR = Path(__file__).resolve().parent
if str(_VERIFIERS_DIR) not in sys.path:
    sys.path.insert(0, str(_VERIFIERS_DIR))

import flint
from flint import acb, acb_mat, acb_poly, arb, fmpq

from verify_all import (
    REPO_ROOT,
    _require,
    dumps_strict_json,
    load_strict_json_file,
    loads_strict_json,
)

_ASCII_RATIONAL_RE = re.compile(
    r"[+-]?(?:[0-9]+/[0-9]+|(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?)",
    flags=re.ASCII,
)


def rational(x):
    if type(x) is int or (type(x) is Decimal and x.is_finite()):
        return Fraction(x)
    if type(x) is str and _ASCII_RATIONAL_RE.fullmatch(x):
        return Fraction(x)
    if type(x) is list and len(x) == 2 and all(type(t) is int for t in x):
        return Fraction(*x)
    raise ValueError("Expected a finite decimal or rational scalar")


def real(q):
    return arb(fmpq(q.numerator, q.denominator))


def _arb_from_val(x):
    return real(rational(x))


def _acb_from_val(x):
    if type(x) is dict and set(x) == {"re", "im"}:
        return acb(_arb_from_val(x["re"]), _arb_from_val(x["im"]))
    return acb(_arb_from_val(x))


def vector(a):
    _require(type(a) is list and len(a) > 0, "Expected a nonempty coefficient array")
    return [_acb_from_val(x) for x in a]


def profile(a, basis, name):
    _require(basis in ("monomial", "chebyshev_T"), "Unknown profile basis")
    _require(type(a) is list and len(a) > 0, "Expected a nonempty profile")
    q = []
    for z in a:
        if type(z) is dict and set(z) == {"re", "im"} and not rational(z["im"]):
            z = z["re"]
        q.append(rational(z))
    # T_k(1) = 1, T_k'(1) = k^2. Monomials have derivative k at 1.
    power = 1 if basis == "monomial" else 2
    if sum(q) or sum(k**power * t for k, t in enumerate(q)):
        raise ValueError(f"{name} fails finite energy: need value and derivative zero at x=1")
    return [acb(real(t)) for t in q]


def endpoint(x, upper):
    _require(x.is_finite(), "Nonfinite ball")
    t = x.upper() if upper else x.lower()
    _require(t.is_exact() and t.is_finite(), "Invalid dyadic endpoint")
    return t


def up(x):
    return endpoint(x, True)


def lo(x):
    return endpoint(x, False)


def mag(x):
    return up(x.abs_upper())


def norm_nu(v, nu, start=0):
    """Upper norm, summing every coefficient including uncertain zeros."""
    s = arb(0)
    weight = nu ** start
    for z in v[start:]:
        s += mag(z) * weight
        weight *= nu
    return up(s)


def lower_norm(v, nu):
    return lo(sum((z.abs_lower() * nu**k for k, z in enumerate(v)), arb(0)))


def check_mode(m):
    _require(type(m) is int and m >= 2, "Angular harmonic m must be an integer >= 2")


class ChebyshevOperatorEngine:
    """Exact Chebyshev algebra and exact Howard-Gupta operator T_m = B_m G_m^{-1}."""

    def __init__(self, m: int):
        check_mode(m)
        self.m = m
        self._half = acb(arb(1) / 2)
        self._T_col_cache: Dict[int, List[arb]] = {}

    def mul(self, f: List[acb], g: List[acb]) -> List[acb]:
        if not f or not g:
            return [acb(0)]
        out = [acb(0)] * (len(f) + len(g) - 1)
        for j, fj in enumerate(f):
            for k, gk in enumerate(g):
                prod = fj * gk * self._half
                out[j + k] += prod
                out[abs(j - k)] += prod
        return out

    @staticmethod
    def multiplier(f):
        """Apply a fixed Chebyshev multiplier to many columns via Laurent products."""
        def lift(a):
            side = [acb(t) / 2 for t in a[1:]]
            return acb_poly(side[::-1] + [acb(a[0])] + side)

        fixed = lift(f)

        def multiply(g):
            p = fixed * lift(g)
            d = len(f) + len(g) - 2
            return [p[d]] + [2 * p[d + k] for k in range(1, d + 1)]
        return multiply

    def add(self, f: List[acb], g: List[acb]) -> List[acb]:
        n = max(len(f), len(g))
        out = [acb(0)] * n
        for i in range(len(f)):
            out[i] += f[i]
        for i in range(len(g)):
            out[i] += g[i]
        return out

    def sub(self, f: List[acb], g: List[acb]) -> List[acb]:
        n = max(len(f), len(g))
        out = [acb(0)] * n
        for i in range(len(f)):
            out[i] += f[i]
        for i in range(len(g)):
            out[i] -= g[i]
        return out

    def scale(self, c: acb, f: List[acb]) -> List[acb]:
        return [c * x for x in f]

    def deriv(self, f: List[acb]) -> List[acb]:
        """Exact Chebyshev derivative via back-recurrence."""
        nf = len(f)
        if nf <= 1:
            return [acb(0)]
        out = [acb(0)] * (nf - 1)
        for k in range(nf - 2, -1, -1):
            rhs = acb(arb(2 * (k + 1))) * f[k + 1]
            if k + 2 < nf - 1:
                rhs += out[k + 2]
            if k == 0:
                out[0] = rhs * self._half
            else:
                out[k] = rhs
        return out

    def monomials_to_T(self, mono_coeffs: List[acb]) -> List[acb]:
        if not mono_coeffs:
            return [acb(0)]
        x_poly = [acb(0), acb(1)]
        pow_x = [acb(1)]
        res = [acb(0)]
        for k, ck in enumerate(mono_coeffs):
            res = self.add(res, self.scale(ck, pow_x))
            if k + 1 < len(mono_coeffs):
                pow_x = self.mul(pow_x, x_poly)
        return res

    def exact_Ginv_col(self, n: int) -> List[arb]:
        """Exact closed-form vector y = G_m^{-1} T_n in Chebyshev basis T_0..T_n."""
        m = self.m
        y = [arb(0)] * (n + 1)
        y[n] = -arb(1) / arb((n + m) * (n + m + 1))
        if n < 2:
            return y
        S = arb(n) * y[n]
        k = n - 2
        while k >= 0:
            wk = arb(1) / 2 if k == 0 else arb(1)
            y[k] = -arb(2 * (2 * m + 1)) * wk * S / arb((k + m) * (k + m + 1))
            if k >= 2:
                S = S * arb((k - m) * (k - m - 1)) / arb((k + m) * (k + m + 1))
            k -= 2
        return y

    def exact_T_col(self, n: int) -> List[arb]:
        """Exact column T_m T_n = B_m (G_m^{-1} T_n) in Chebyshev basis T_0..T_{n+1}."""
        if n in self._T_col_cache:
            return self._T_col_cache[n]
        m = self.m
        y = self.exact_Ginv_col(n)
        out = [arb(0)] * (n + 2)
        half = arb(1) / 2
        for k, yk in enumerate(y):
            out[k] -= yk
            if k == 0:
                out[1] -= arb(m) * yk
            else:
                out[k - 1] += half * arb(k - m) * yk
                out[k + 1] -= half * arb(k + m) * yk
        self._T_col_cache[n] = out
        return out

    def apply_T(self, v: List[acb]) -> List[acb]:
        nv = len(v)
        if nv == 0:
            return [acb(0)]
        out = [acb(0)] * (nv + 1)
        for n in range(nv):
            vn = v[n]
            col = self.exact_T_col(n)
            for j, cj in enumerate(col):
                out[j] += vn * acb(cj)
        return out

    def apply_Ginv(self, v: List[acb]) -> List[acb]:
        nv = len(v)
        if nv == 0:
            return [acb(0)]
        out = [acb(0)] * nv
        for n in range(nv):
            vn = v[n]
            col = self.exact_Ginv_col(n)
            for j, cj in enumerate(col):
                out[j] += vn * acb(cj)
        return out

    def lower_tail(self, N, nu):
        m = self.m
        a = arb(N)
        pref = (a**2 / 6 + a / 4) / ((N - 2) ** 2 * (N - 1) ** 2)
        return up(pref * (2 * (2 * m + 1) / nu**2 + 2 * m * (2 * m + 1) / nu**3))

    def T_tail_bound(self, N: int, nu: arb) -> arb:
        """Bound ||T_m pi_{>=N}|| for m >= 2, nu >= 1 via fourth-power telescoping."""
        m = self.m
        if N < m + 2:
            best = self.T_tail_bound(m + 2, nu)
            for n in range(N, m + 2):
                col = self.exact_T_col(n)
                s = arb(0)
                nu_pow = arb(1)
                for j in range(len(col)):
                    s += mag(col[j]) * nu_pow
                    nu_pow *= nu
                val = up(s / (nu ** n))
                if val > best:
                    best = val
            return best
        aN = arb(N)
        am = arb(m)
        t_plus = nu / (arb(2) * (aN + am + arb(1)))
        t_zero = arb(1) / ((aN + am) * (aN + am + arb(1)))
        t_minus = ((aN + arb(3) * am + arb(2)) / (arb(2) * (aN + am) * (aN + am + arb(1)))) / nu
        return up(t_plus + t_zero + t_minus + self.lower_tail(N, nu))

    def Ginv_norm_bound(self, nu: arb) -> arb:
        """Rigorous upper bound for ||G_m^{-1}||_{l^1_nu -> l^1_nu}."""
        m = self.m
        N0 = m + 10
        best = up(
            arb(1) / arb((N0 + m) * (N0 + m + 1))
            + arb(2 * m + 1) / (arb((N0 - 2) * (N0 - 1)) * (nu ** 2))
        )
        for n in range(N0):
            col = self.exact_Ginv_col(n)
            s = arb(0)
            nu_pow = arb(1)
            for j in range(len(col)):
                s += mag(col[j]) * nu_pow
                nu_pow *= nu
            val = up(s / (nu ** n))
            if val > best:
                best = val
        return best

    norm_nu = staticmethod(norm_nu)


def _induced_matrix_norms(A: acb_mat, N: int, nu: arb, alpha_c: arb) -> Dict[str, arb]:
    nu_pows = [nu ** n for n in range(N)]
    c_to_c = mag(A[0, 0])
    v_to_c = arb(0)
    for k in range(N):
        val = up(alpha_c * mag(A[0, 1 + k]) / nu_pows[k])
        if val > v_to_c:
            v_to_c = val

    c_to_v = arb(0)
    for j in range(N):
        c_to_v += mag(A[1 + j, 0]) * nu_pows[j]
    c_to_v = up(c_to_v / alpha_c)

    v_to_v = arb(0)
    for k in range(N):
        col_sum = arb(0)
        for j in range(N):
            col_sum += mag(A[1 + j, 1 + k]) * nu_pows[j]
        val = up(col_sum / nu_pows[k])
        if val > v_to_v:
            v_to_v = val

    row0_tot = up(c_to_c + v_to_c)
    rowv_tot = up(c_to_v + v_to_v)
    total = row0_tot if row0_tot >= rowv_tot else rowv_tot
    v_to_E = v_to_c if v_to_c >= v_to_v else v_to_v
    return {
        "c_to_c": c_to_c,
        "v_to_c": v_to_c,
        "c_to_v": c_to_v,
        "v_to_v": v_to_v,
        "total": total,
        "v_to_E": v_to_E,
    }


def _compute_poly_inv_bar(W, M):
    matrix = acb_mat(M, M)
    for k in range(M):
        for j, w in enumerate(W):
            if j + k < M:
                matrix[j + k, k] += w / 2
            if abs(j - k) < M:
                matrix[abs(j - k), k] += w / 2
    rhs = acb_mat(M, 1)
    rhs[0, 0] = 1
    return matrix.solve(rhs).mid().entries()


def _certify_elsasser_inverse(
    eng: ChebyshevOperatorEngine, W: List[acb], S_bar: List[acb], nu: arb
) -> Tuple[bool, arb, arb, arb]:
    E = eng.sub([acb(1)], eng.mul(W, S_bar))
    delta = eng.norm_nu(E, nu)
    if not (delta < arb(1)):
        return False, delta, arb(0), arb(0)
    one_minus_d = lo(arb(1) - delta)
    if not (one_minus_d > 0):
        return False, delta, arb(0), arb(0)
    norm_S = eng.norm_nu(S_bar, nu)
    s0 = up(norm_S / one_minus_d)
    eps_S = up((norm_S * delta) / one_minus_d)
    return True, delta, s0, eps_S


def _verify(cert):
    allowed = set(
        (
            "mode dps m nu c_bar v_bar ell alpha_c profile_basis omega_poly "
            "b_poly M_inv s_plus_bar s_minus_bar r_0 require_magnetic"
        ).split()
    )
    _require(type(cert) is dict and not (set(cert) - allowed), "Unexpected certificate key or type")
    _require(cert.get("mode", "ideal_mhd_hg") == "ideal_mhd_hg", "Unsupported certificate mode")
    _require(type(cert.get("require_magnetic", False)) is bool, "require_magnetic must be boolean")
    dps = cert.get("dps", 50)
    _require(type(dps) is int and dps >= 30, "Working precision dps must be an integer >= 30")
    flint.ctx.dps = dps
    m = cert["m"]
    check_mode(m)
    basis = cert.get("profile_basis", "monomial")
    om_raw = profile(cert["omega_poly"], basis, "Omega")
    bp_raw = profile(cert["b_poly"], basis, "B")
    nu = _arb_from_val(cert["nu"])
    _require(bool(lo(nu) >= 1), f"Banach algebra weight nu must satisfy nu >= 1, got {nu}")

    c_bar = _acb_from_val(cert["c_bar"])
    v_bar = vector(cert["v_bar"])
    N = len(v_bar)
    _require(N >= 4, "Truncation dimension N must be >= 4.")

    if "ell" in cert:
        ell = vector(cert["ell"])
        _require(len(ell) == N, "Normalization vector ell must have length N.")
    else:
        ell = [acb(1)] + [acb(0)] * (N - 1)

    alpha_c = _arb_from_val(cert.get("alpha_c", "1"))
    _require(bool(lo(alpha_c) > 0), "Scaling weight alpha_c must be > 0.")

    M_inv = cert.get("M_inv", max(N + 20, 4 * max(len(om_raw), len(bp_raw)) + 40))
    _require(type(M_inv) is int and M_inv >= 1, "M_inv must be a positive integer")
    r_0 = _arb_from_val(cert["r_0"])
    _require(bool(lo(r_0) > 0), "r_0 must be strictly positive")
    eng = ChebyshevOperatorEngine(m)
    Om, Bp = (eng.monomials_to_T(om_raw), eng.monomials_to_T(bp_raw)) if (basis == "monomial") else (om_raw, bp_raw)

    # Step 1: Exact Elsasser factors W_+/- = Omega +/- B - c_bar
    Wp = eng.sub(eng.add(Om, Bp), [c_bar])
    Wm = eng.sub(eng.sub(Om, Bp), [c_bar])
    Wp_p = eng.deriv(Wp)
    Wm_p = eng.deriv(Wm)

    if "s_plus_bar" in cert:
        Sp_bar = vector(cert["s_plus_bar"])
    else:
        Sp_bar = _compute_poly_inv_bar(Wp, M_inv)
    if "s_minus_bar" in cert:
        Sm_bar = vector(cert["s_minus_bar"])
    else:
        Sm_bar = _compute_poly_inv_bar(Wm, M_inv)

    ok_p, delta_p, sp0, eps_Sp = _certify_elsasser_inverse(eng, Wp, Sp_bar, nu)
    ok_m, delta_m, sm0, eps_Sm = _certify_elsasser_inverse(eng, Wm, Sm_bar, nu)
    if not (ok_p and ok_m):
        return {
            "verdict": "REJECTED",
            "reason": f"Neumann series failed for Elsasser inverses W_+/-^-1: delta_+={delta_p}, delta_-={delta_m}.",
            "delta_p": str(delta_p),
            "delta_m": str(delta_m),
        }

    norm_Wp_p = eng.norm_nu(Wp_p, nu)
    norm_Wm_p = eng.norm_nu(Wm_p, nu)
    norm_Sp_bar = eng.norm_nu(Sp_bar, nu)
    norm_Sm_bar = eng.norm_nu(Sm_bar, nu)

    R_bar = eng.add(eng.mul(Sp_bar, Wp_p), eng.mul(Sm_bar, Wm_p))
    eps_R = up(eps_Sp * norm_Wp_p + eps_Sm * norm_Wm_p)
    norm_R0 = up(eng.norm_nu(R_bar, nu) + eps_R)

    Sp_bar_sq = eng.mul(Sp_bar, Sp_bar)
    Sm_bar_sq = eng.mul(Sm_bar, Sm_bar)
    Rc_bar = eng.add(eng.mul(Sp_bar_sq, Wp_p), eng.mul(Sm_bar_sq, Wm_p))
    eps_Rc = up(
        eps_Sp * (sp0 + norm_Sp_bar) * norm_Wp_p
        + eps_Sm * (sm0 + norm_Sm_bar) * norm_Wm_p
    )

    # Step 2: Finite Jacobian J_F and finite-to-tail spillover
    Tv_bar = eng.apply_T(v_bar)
    norm_Tv_bar = eng.norm_nu(Tv_bar, nu)
    Rc_Tv_bar = eng.mul(Rc_bar, Tv_bar)

    J_F = acb_mat(N + 1, N + 1)
    J_F[0, 0] = acb(0)
    for k in range(N):
        J_F[0, 1 + k] = ell[k]
    for j in range(N):
        J_F[1 + j, 0] = Rc_Tv_bar[j] if j < len(Rc_Tv_bar) else acb(0)

    fin_to_tail_v = arb(0)
    nu_pows = [nu ** k for k in range(N)]
    multiply_R = eng.multiplier(R_bar)
    for k in range(N):
        RTek = multiply_R(eng.exact_T_col(k))
        for j in range(N):
            val = RTek[j] if j < len(RTek) else acb(0)
            if j == k:
                val += acb(1)
            J_F[1 + j, 1 + k] = val
        spill_k = eng.norm_nu(RTek, nu, start=N)
        ratio_k = up(spill_k / nu_pows[k])
        if ratio_k > fin_to_tail_v:
            fin_to_tail_v = ratio_k

    # Freeze an exact dyadic preconditioner. Z0 checks against the full J_F.
    A_F = J_F.inv().mid()
    A_norms = _induced_matrix_norms(A_F, N, nu, alpha_c)
    A_vv_ext = max(A_norms["v_to_v"], arb(1))

    # Step 3: Residual Y_0 >= ||A F(c_bar, v_bar)||_E
    F0_bar = -acb(1)
    for k in range(N):
        F0_bar += ell[k] * v_bar[k]
    w_bar = eng.add(v_bar, eng.mul(R_bar, Tv_bar))
    r_F = acb_mat(N + 1, 1)
    r_F[0, 0] = F0_bar
    for j in range(N):
        r_F[1 + j, 0] = w_bar[j] if j < len(w_bar) else acb(0)
    Ar_F = A_F * r_F

    delta_Y = up(eps_R * norm_Tv_bar)
    w_bar_tail = eng.norm_nu(w_bar, nu, start=N)

    Y0_c = up(alpha_c * mag(Ar_F[0, 0]) + A_norms["v_to_c"] * delta_Y)
    Y0_v_fin = arb(0)
    for j in range(N):
        Y0_v_fin += mag(Ar_F[1 + j, 0]) * nu_pows[j]
    Y0_v = up(Y0_v_fin + w_bar_tail + A_vv_ext * delta_Y)
    Y0 = Y0_c if Y0_c >= Y0_v else Y0_v

    # Step 4: Z_0 >= ||I_F - A_F J_F||_{E_F -> E_F}
    I_F = acb_mat(N + 1, N + 1)
    for i in range(N + 1):
        I_F[i, i] = acb(1)
    B0 = I_F - A_F * J_F
    Z0 = _induced_matrix_norms(B0, N, nu, alpha_c)["total"]

    # Step 5: Infinite-dimensional Z_1 >= ||A (DF(c_bar, v_bar) - A^dagger)||_{E -> E}
    tau_0 = eng.T_tail_bound(0, nu)
    tau_N = eng.T_tail_bound(N, nu)

    err_c_norm = up((eps_Rc * norm_Tv_bar) / alpha_c)
    err_vfin_norm = up(eps_R * tau_0)
    fin_to_tail_c = up(eng.norm_nu(Rc_Tv_bar, nu, start=N) / alpha_c)

    N_split = N + min(len(R_bar), 500)
    tail_to_fin_c_out = arb(0)
    tail_to_fin_v_out = arb(0)
    for n in range(N, N_split):
        col = multiply_R(eng.exact_T_col(n))
        col_fin = acb_mat(N + 1, 1, [acb(0)] + col[:N])
        Acol = A_F * col_fin
        nu_n = nu ** n
        c_val = up((alpha_c * mag(Acol[0, 0])) / nu_n + A_norms["v_to_c"] * eps_R * tau_N)
        if c_val > tail_to_fin_c_out:
            tail_to_fin_c_out = c_val
        v_sum = arb(0)
        for j in range(N):
            v_sum += mag(Acol[1 + j, 0]) * nu_pows[j]
        v_val = up(v_sum / nu_n + A_norms["v_to_v"] * eps_R * tau_N)
        if v_val > tail_to_fin_v_out:
            tail_to_fin_v_out = v_val

    tau_Nsplit = eng.T_tail_bound(N_split, nu)
    if N_split >= N + len(R_bar) and N_split >= m + 2:
        t_lower_split = eng.lower_tail(N_split, nu)
        rem_in_fin = up(eng.norm_nu(R_bar, nu) * t_lower_split + eps_R * tau_Nsplit)
    else:
        rem_in_fin = up(norm_R0 * tau_Nsplit)

    rem_c = up(A_norms["v_to_c"] * rem_in_fin)
    rem_v = up(A_norms["v_to_v"] * rem_in_fin)
    if rem_c > tail_to_fin_c_out:
        tail_to_fin_c_out = rem_c
    if rem_v > tail_to_fin_v_out:
        tail_to_fin_v_out = rem_v

    tail_to_tail = up(norm_R0 * tau_N)

    Z1_c_from_v = max(up(A_norms["v_to_c"] * err_vfin_norm), tail_to_fin_c_out)
    Z1_c = up(A_norms["v_to_c"] * err_c_norm + Z1_c_from_v)

    Z1_v_from_c = up(A_vv_ext * err_c_norm + fin_to_tail_c)
    Z1_v_from_vfin = up(A_vv_ext * err_vfin_norm + fin_to_tail_v)
    Z1_v_from_vtail = up(tail_to_fin_v_out + tail_to_tail)
    Z1_v = up(Z1_v_from_c + max(Z1_v_from_vfin, Z1_v_from_vtail))

    Z1 = Z1_c if Z1_c >= Z1_v else Z1_v
    if not (Z1 > 0):
        return {"verdict": "REJECTED", "reason": "Computed Z_1 is not strictly positive."}

    # Step 6: Z_2(r) bound and Radii-Polynomial test at r_0
    A_v_to_E_ext = max(A_norms["v_to_c"], A_vv_ext)
    r_c = up(r_0 / alpha_c)
    r_v = up(r_0)

    rho_p = up(sp0 * r_c)
    rho_m = up(sm0 * r_c)
    if not (rho_p < arb(1) and rho_m < arb(1)):
        return {
            "verdict": "REJECTED",
            "reason": f"Elsasser Neumann ball failed at r_0: rho_+={rho_p}, rho_-={rho_m}.",
            "Y0": str(Y0),
            "Z0": str(Z0),
            "Z1": str(Z1),
        }

    sp_r = up(sp0 / lo(arb(1) - rho_p))
    sm_r = up(sm0 / lo(arb(1) - rho_m))

    M1_r = up((sp_r ** 2) * norm_Wp_p + (sm_r ** 2) * norm_Wm_p)
    M2_r = up(arb(2) * (sp_r ** 3) * norm_Wp_p + arb(2) * (sm_r ** 3) * norm_Wm_p)

    B2_r = up(
        M2_r * (norm_Tv_bar + tau_0 * r_v) / (alpha_c ** 2)
        + arb(2) * M1_r * tau_0 / alpha_c
    )
    Z2_r = up(A_v_to_E_ext * B2_r)

    Z_sum = up(Z0 + Z1)
    kappa = up(Z_sum + Z2_r * r_0)
    p_r0 = up(Z2_r * (r_0 ** 2) - (arb(1) - Z_sum) * r_0 + Y0)

    im_c_lower = lo(c_bar.imag - r_c)
    re_lam_lower = lo(arb(m) * im_c_lower)
    v_norm_lower = lo(lower_norm(v_bar, nu) - r_v)

    u_bar = eng.apply_Ginv(v_bar)
    Bu_bar = eng.mul(Bp, u_bar)
    norm_B = eng.norm_nu(Bp, nu)
    Ginv_norm = eng.Ginv_norm_bound(nu)
    Bu_norm_lower = lo(lower_norm(Bu_bar, nu) - up(norm_B * Ginv_norm * r_v))

    finite_ok = all(
        x.is_finite()
        for x in (
            delta_p,
            delta_m,
            rho_p,
            rho_m,
            Y0,
            Z0,
            Z1,
            Z2_r,
            kappa,
            p_r0,
            re_lam_lower,
            v_norm_lower,
            Bu_norm_lower,
        )
    )
    checks = {
        "finite_energy_double_zeros": True,
        "all_bounds_finite": bool(finite_ok),
        "neumann_W_pm_inv": bool(delta_p < arb(1) and delta_m < arb(1)),
        "neumann_W_pm_ball": bool(rho_p < arb(1) and rho_m < arb(1)),
        "Z0_plus_Z1_lt_1": bool(Z_sum < arb(1)),
        "Z1_strictly_positive": bool(Z1 > 0),
        "p_r0_strictly_negative": bool(p_r0 < arb(0)),
        "kappa_lt_1": bool(kappa < arb(1)),
        "strict_instability_Re_lambda_gt_0": bool(re_lam_lower > arb(0)),
        "eigenfunction_nontrivial": bool(v_norm_lower > arb(0)),
    }
    if cert.get("require_magnetic", False):
        checks["magnetic_component_nontrivial"] = bool(Bu_norm_lower > arb(0))

    passed = all(checks.values())
    endpoints = dict(
        delta_p=delta_p,
        delta_m=delta_m,
        rho_p=rho_p,
        rho_m=rho_m,
        Y0=Y0,
        Z0=Z0,
        Z1=Z1,
        Z1_tail_to_tail=tail_to_tail,
        Z1_tail_to_fin_c=tail_to_fin_c_out,
        Z1_tail_to_fin_v=tail_to_fin_v_out,
        Z2_r0=Z2_r,
        r_c=r_c,
        r_v=r_v,
        kappa=kappa,
        p_r0=p_r0,
        v_norm_lower=v_norm_lower,
        Bu_norm_lower=Bu_norm_lower,
        Re_lambda_lower=re_lam_lower,
        Re_lambda_upper=up(m * (c_bar.imag + r_c)),
        norm_R_bar=eng.norm_nu(R_bar, nu),
        w_bar_tail=w_bar_tail,
    )
    _require(all(t.is_exact() and t.is_finite() for t in endpoints.values()), "Invalid output endpoint")
    return {
        "verdict": "VERIFIED_PASS" if passed else "REJECTED",
        "mode": "ideal_mhd_hg",
        "m": m,
        "N": N,
        "nu": str(nu),
        "dps": dps,
        "checks": checks,
        "bounds": {"r_0": str(r_0), **{k: str(t) for k, t in endpoints.items()}},
        "exact_endpoints": {k: str(t.fmpq()) for k, t in endpoints.items()},
        "certified_eigenvalue": {
            "c_re": str(c_bar.real),
            "c_im": str(c_bar.imag),
            "c_radius": str(r_c),
            "Re_lambda_lower": str(re_lam_lower),
            "Re_lambda_interval": f"[{re_lam_lower}, {up(arb(m) * (c_bar.imag + r_c))}]",
            "v_norm_lower": str(v_norm_lower),
            "Bu_norm_lower": str(Bu_norm_lower),
        },
    }


def verify_ideal_mhd_hg(cert):
    old_prec = flint.ctx.prec
    try:
        return _verify(cert)
    except (ValueError, TypeError, KeyError, ArithmeticError) as exc:
        return {"verdict": "REJECTED", "reason": str(exc)}
    finally:
        flint.ctx.prec = old_prec


def verify_certificate_bytes(raw: bytes, label: str = "<bytes>", *, require_trailing_lf: bool = False):
    try:
        cert = loads_strict_json(raw, label, float_mode="decimal", require_trailing_lf=require_trailing_lf)
        return verify_ideal_mhd_hg(cert)
    except (OSError, ValueError) as exc:
        return {"verdict": "REJECTED", "reason": str(exc)}


def verify_certificate_file(path):
    try:
        cert = load_strict_json_file(Path(path), float_mode="decimal", require_trailing_lf=False)
        return verify_ideal_mhd_hg(cert)
    except (OSError, ValueError) as exc:
        return {"verdict": "REJECTED", "reason": str(exc)}


def selftest() -> int:
    base_path = REPO_ROOT / "certs" / "plane" / "pc2_mhd_beta010.json"
    base = load_strict_json_file(base_path, float_mode="decimal", require_trailing_lf=False)
    _require(verify_ideal_mhd_hg(deepcopy(base))["verdict"] == "VERIFIED_PASS", "plane baseline failed")

    bad_mode = deepcopy(base)
    bad_mode["m"] = True
    _require(verify_ideal_mhd_hg(bad_mode)["verdict"] == "REJECTED", "bool mode not rejected")

    bad_tail = deepcopy(base)
    bad_tail["v_bar"][-1] = {"re": "1e-4", "im": "0"}
    _require(verify_ideal_mhd_hg(bad_tail)["verdict"] == "REJECTED", "corrupt tail not rejected")

    _require(verify_certificate_bytes(b'\xef\xbb\xbf{"m":2}\n')["verdict"] == "REJECTED", "BOM not rejected")
    _require(verify_certificate_bytes(b'{"m":2,"m":2}\n')["verdict"] == "REJECTED", "duplicate key not rejected")
    print("PLANE_MHD_VERIFIER SELFTEST PASS")
    return 0


def main() -> None:
    if sys.argv[1:] == ["--selftest"]:
        sys.exit(selftest())
    if len(sys.argv) != 2:
        print("Usage: plane_mhd_verifier.py <certificate.json> | --selftest", file=sys.stderr)
        sys.exit(2)
    res = verify_certificate_file(sys.argv[1])
    print(dumps_strict_json(res, indent=2))
    sys.exit(0 if res.get("verdict") == "VERIFIED_PASS" else 1)


if __name__ == "__main__":
    main()
