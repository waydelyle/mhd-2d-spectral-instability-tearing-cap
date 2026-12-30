# Complete Proofs: Theorems 1, 2, 3a, and Lemmas 1-2

**What is computer-assisted.** Theorem 1 uses the inequalities checked by `verifiers/plane_mhd_verifier.py` and the exact rational finite-energy check in `verifiers/plane_profile_gate.py` for each input certificate in `certs/plane/`. Theorem 3a(iv) uses the sign of nine numbers checked by `verifiers/tearing_variational_cert.py` on `certs/tearing/tearing_certs.json`. Theorem 2 uses one certified unstable eigenpair supplied by Theorem 1 (specifically `pc2_mhd_beta010` / `m2_b010`). Everything else below is proved analytically or quoted from the standard references listed next. Theorem 3b (finite-dissipation disk eigenpair enclosures) is proved separately in `paper/DISK_CAP_PROOFS.md`.

**Quoted standard results.**
- [EN] K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Springer, 2000: invariant dense subspaces are cores (Prop. II.1.7), Lumer-Phillips, bounded perturbation, Gearhart-Pruess, and the relation between growth bound, essential growth bound, and spectral bound (Section IV.2).
- [ABHN] W. Arendt, C. J. K. Batty, M. Hieber, and F. Neubrander, *Vector-Valued Laplace Transforms and Cauchy Problems*, Birkhauser, 2011, Section 3.1: a strongly continuous exponentially bounded family whose Laplace transform is a resolvent is a $C_0$-semigroup.
- [H] D. Henry, *Geometric Theory of Semilinear Parabolic Equations*, LNM 840, Springer, 1981, Lemma 7.1.1 (weakly singular Gronwall). [V] J. Voigt, *Monatsh. Math.* 90 (1980), 153-161. [GS] I. C. Gohberg and E. I. Sigal (1971). For [H], [V], and [GS] a direct self-contained argument is also given, so nothing rests on the exact form of those statements.
- [FGW] A. Ferrero, F. Gazzola, and T. Weth, On a fourth order Steklov eigenvalue problem, *Analysis* 25 (2005), 315-343 (Theorem 1.3): sharp constant $m/(m+1)$ for curved-wall stress-free coercivity on the disk (reproduced self-contained in Lemma 16.1).
- Also: analytic Fredholm theorem, Weyl's theorem, Rellich's theorem, and the algebra property of $H^s(\mathbb{R}^2)$ for $s > 1$.

**Notation.** $\nabla^\perp \psi = J \nabla \psi$, with $J$ rotation by $+90^\circ$, so $u = \nabla^\perp \psi$ has $u_r = -(1/r)\partial_\theta \psi$ and $u_\theta = \partial_r \psi$. $L^2_\sigma$ is the space of divergence-free fields in $L^2(\mathbb{R}^2)$, $\mathbb{P}$ is the Leray projector, $U = (u, b) \in (L^2_\sigma)^2$ (complexified), and $|U|$ is the $L^2$ norm. For a radial function $F$, $q_F = F'' + 3F'/r$. $D_k = \partial_r^2 + (1/r)\partial_r - k^2/r^2$. $\Lambda = (-\Delta)^{1/2}$. $X_k$ is the closed subspace of $(L^2_\sigma)^2$ of angular mode $k$, that is $U(R_s x) = e^{iks} R_s U(x)$ for rotations $R_s$. For $k \neq 0$ its elements are $\nabla^\perp((\phi, a)(r) e^{ik\theta})$ and

    (1)   |\phi/r| <= |u|/|k|,   |a/r| <= |b|/|k|,   |u|^2 = 2\pi \int (|\phi'|^2 + k^2 |\phi|^2/r^2) r dr.

Backgrounds are $\bar{u} = r\Omega(r)e_\theta$, $\bar{b} = rB(r)e_\theta$. The linearized ideal operator is

    (2)   L_0 U = -\mathbb{P}( \bar{u}\cdot\nabla u + u\cdot\nabla\bar{u} - \bar{b}\cdot\nabla b - b\cdot\nabla\bar{b},
                               \bar{u}\cdot\nabla b + u\cdot\nabla\bar{b} - \bar{b}\cdot\nabla u - b\cdot\nabla\bar{u} ).

---

# Part I. Theorem 1 and the Ideal Operator

## 1. Statement

Let $x = (r^2 - 1)/(r^2 + 1)$, let $\Omega$ and $B$ be real polynomials in $x$, and assume

    (3)   m >= 2 an integer,   \Omega(1) = \Omega'(1) = B(1) = B'(1) = 0   (derivatives in x).

**Lemma 0 (finite energy).** Let $F \neq 0$ be a polynomial in $x$ with a zero of exact order $k \ge 0$ at $x = 1$. Then $r F(x(r)) \in L^2(\mathbb{R}^2)$ if and only if $k \ge 2$. Under (3), $\bar{u}$ and $\bar{b}$ are smooth on $\mathbb{R}^2$ with $|D^j \bar{u}| + |D^j \bar{b}| \le C_j \langle x \rangle^{-3-j}$ for all $j$.

*Proof.* $1 - x = 2/(1 + r^2)$, so $F = c r^{-2k}(1 + O(r^{-2}))$ with $c \neq 0$ and $|rF|^2 r \sim c^2 r^{3-4k}$, integrable at infinity iff $4k - 3 > 1$, i.e. $k \ge 2$ for integers. Near $r = 0$ there is no obstruction. $F$ is a polynomial in $x = 1 - 2/(1 + |x|^2)$, so it is smooth on $\mathbb{R}^2$, and for $k \ge 2$ it is a combination of $(1 + |x|^2)^{-j}$, $j \ge 2$. Hence the field $F(x) Jx$ and its derivatives have the stated decay. QED

In particular, a simple zero such as $\Omega = 1 - x^2$ gives $|\bar{u}| \sim 1/r$ and infinite energy. Both `verifiers/plane_mhd_verifier.py` and `verifiers/plane_profile_gate.py` enforce (3) in exact rational arithmetic.

**Theorem 1.** Assume (3) and suppose `verifiers/plane_mhd_verifier.py` returns `VERIFIED_PASS` on an input with these data. Then there exist $c^*$ with $|c^* - \bar{c}| \le r_0 / \alpha_c$, $\operatorname{Im} c^* > 0$, and $U^* \neq 0$ in $X_m$ with $L_0 U^* = \lambda^* U^*$, $\lambda^* = -i m c^*$, $\operatorname{Re}\lambda^* = m\operatorname{Im} c^* > 0$. Moreover:
(a) $\phi^* e^{im\theta}$ and $a^* e^{im\theta}$ are real-analytic on $\mathbb{R}^2$, and $U^* \in H^s(\mathbb{R}^2)^2$ for every $s$;
(b) if $B \not\equiv 0$ then $a^* \not\equiv 0$;
(c) as $r \to \infty$, $|u^*|$ is exactly of order $r^{-m-1}$, and if $B$ vanishes to exact order $l \ge 2$ at $x = 1$ then $|b^*|$ is exactly of order $r^{-m-1-2l}$. The vorticity is $O(r^{-m-4})$ and the current is exactly of order $r^{-m-2l-2}$.

For `pc2_mhd_beta010` / `m2_b010`, $\Omega = (1 - x^2)^6$, $B = (1 - x^2)^2 / 10$, $m = 2$: $\operatorname{Re}\lambda^* \in [0.284720865688, 0.284720865693]$ (at $N = 480$, $r_c = 9 \times 10^{-13}$), $\bar{u} = 4^6 r^{13}(1 + r^2)^{-12} e_\theta$, and $\bar{b} = 1.6 r^5 (1 + r^2)^{-4} e_\theta$. Across all 14 archived certificates in `certs/plane/`, 12 distinct unstable eigenpairs (11 magnetized) are certified, including 10 sampled $\beta$ values along the Howard-Gupta stabilization branch.

## 2. Exact Reduction

For $U = \nabla^\perp((\phi, a) e^{im\theta})$, the curl of the momentum equation and the scalar potential of the induction equation turn $L_0 U = \lambda U$ with $\lambda = -imc$ into

    (4)   (\Omega - c) D_m \phi - q_\Omega \phi = B D_m a - q_B a,     (\Omega - c) a = B \phi.

(The background vorticity is $2\Omega + r\Omega'$ and its derivative divided by $r$ is $q_\Omega$. The induction equation is $\nabla^\perp$ of a scalar identity of mode $m \neq 0$, so there is no additive constant.) Conversely, if (4) holds and $U \in H^1$, then $(L_0 - \lambda)U$ has zero divergence, zero curl in the first slot, zero stream function in the second slot, and lies in $L^2$, so it vanishes.

Let $\operatorname{Im} c > 0$. Then $\Omega - c$ has no zero, and $\chi := \phi / (\Omega - c)$ gives $\phi = (\Omega - c)\chi$, $a = B\chi$. For any radial $g$,

    (5)   g D_m(g \chi) - q_g g \chi = g^2 D_m \chi + 2 g g'(\chi' - \chi/r),

because the left side is $g^2 D_m\chi + 2gg'\chi' + g(g'' + g'/r)\chi - g(g'' + 3g'/r)\chi$. Applying (5) with $g = \Omega - c$ and $g = B$ and subtracting, with $Q = (\Omega - c)^2 - B^2 = W_+ W_-$ and $W_\pm = \Omega \pm B - c$, gives the Hain-Lust / Howard-Gupta reduced equation (Hain & Lust 1958; Howard & Gupta 1962; Ogilvie & Pringle 1996; Zou et al. 2020):

    (6)   Q D_m \chi + Q'(\chi' - \chi/r) = 0,   equivalently   (r^3 Q (\chi/r)')' = (m^2 - 1) r Q (\chi/r).

Now $r\partial_r = (1 - x^2)\partial_x$. Put $\chi = (1 - x^2)^{m/2} u$. Since $(1 - x^2)\partial_x (1 - x^2)^{m/2} = -mx(1 - x^2)^{m/2}$, multiplying (6) by $r^2 / ((1 - x^2)^{1+m/2} Q)$ gives

    (7)   G_m u + R B_m u = 0,    R = W_+'/W_+ + W_-'/W_-  (x-derivatives),
          G_m u = (1 - x^2)u'' - 2(m+1)x u' - m(m+1)u,    B_m u = (1 - x^2)u' - (mx + 1)u.

Indeed $((1 - x^2)\partial_x - mx)^2 u - m^2 u = (1 - x^2) G_m u$ and $(1 - x^2)u' - mxu - u = B_m u$. Every step is reversible where $Q \neq 0$.

## 3. The Inverse of $G_m$ and the Fourth-Power Tail

Let $\ell^1_\nu$, $\nu \ge 1$, be the Banach algebra of $f = \sum f_n T_n$ with $|f|_\nu = \sum |f_n| \nu^n$. As $T_j T_k = (T_{j+k} + T_{|j-k|})/2$, $|fg|_\nu \le |f|_\nu |g|_\nu$.

**Lemma 3.1.** Set $w_0 = 1/2$, $w_k = 1$ for $k \ge 1$. For $n \ge 0$ define $y_n = -1/((n+m)(n+m+1))$, $S_{n-2} = n y_n$, and for $k = n-2, n-4, \dots \ge 0$,

    y_k = -2(2m+1) w_k S_k / ((k+m)(k+m+1)),    S_{k-2} = S_k (k-m)(k-m-1) / ((k+m)(k+m+1)).

Then $y = \sum y_k T_k$ satisfies $G_m y = T_n$, and $y_k = 0$ for $k < m$ when $n \ge m+2$.

*Proof.* From $(1 - x^2)T_k'' = x T_k' - k^2 T_k$ and $x T_k' = k T_k + 2k \sum'_{j<k, j \equiv k \pmod 2} T_j$ (the $j = 0$ term halved),

    G_m T_k = -(k+m)(k+m+1) T_k - 2(2m+1) k \sum' T_j,

using $k^2 + (2m+1)k + m(m+1) = (k+m)(k+m+1)$. Matching coefficients in $G_m y = T_n$ gives $y_n$ and $-(k+m)(k+m+1)y_k = 2(2m+1)w_k S_k$ with $S_k = \sum_{j > k} j y_j$. Then $S_{k-2} = S_k + k y_k$, and $(k+m)(k+m+1) - 2(2m+1)k = (k-m)(k-m-1)$. This factor vanishes at $k = m$ and $k = m+1$. If $n \ge m+2$, the one of $m, m+1$ with the parity of $n$ is at most $n-2$, so the recursion passes through it and all later $S$ and $y$ vanish. QED

$G_m$ is injective on bounded functions: $G_m u = 0$ means $\chi = (1 - x^2)^{m/2}u$ is a linear combination of $r^m$ and $r^{-m}$, and then $u$ is unbounded at $x = 1$ or $x = -1$.

**Lemma 3.2 (cancellation and tail).** Let $m \ge 2$, $n \ge m+2$, $y = G_m^{-1}T_n$, and $\mathcal{T}_m := B_m G_m^{-1}$.
(i) For $2 \le k \le n-2$ with $k \equiv n \pmod 2$, the coefficient of $T_{k-1}$ in $B_m y$ has modulus $2m(2m+1)|k-m||S_k|/((k+m-1)(k+m)(k+m+1))$.
(ii) $|S_k| \le |S_{n-2}| (k(k+1)/((n-2)(n-1)))^2$ for $m \le k \le n-2$.
(iii) $|\mathcal{T}_m T_n|_\nu / \nu^n \le \tau(n)$, where

    \tau(n) = \nu/(2(n+m+1)) + 1/((n+m)(n+m+1)) + (n+3m+2)/(2(n+m)(n+m+1)\nu)
              + (n^2/6 + n/4)/((n-2)^2(n-1)^2) * ( 2(2m+1)/\nu^2 + 2m(2m+1)/\nu^3 ),

and $\tau$ decreases in $n$. In particular $\mathcal{T}_m$ is bounded on $\ell^1_\nu$ and $|\mathcal{T}_m \pi_{\ge N}| \le \tau(N)$ for $N \ge m+2$.

*Proof.* $B_m T_k = -T_k + ((k-m)/2)T_{k-1} - ((k+m)/2)T_{k+1}$ for $k \ge 1$, and $B_m T_0 = -T_0 - m T_1$.

(i) The coefficient is $((k-m)/2)y_k - ((k-2+m)/2)y_{k-2}/w_{k-2}$, where the division accounts for the $T_0$ formula. Inserting Lemma 3.1 gives $-(2m+1) S_k (k-m)/((k+m)(k+m+1)) [1 - (k-m-1)/(k+m-1)]$, and the bracket equals $2m/(k+m-1)$.

(ii) $S_{j-2}/S_j$ has modulus $(j-m)(j-m-1)/((j+m)(j+m+1))$ for $j \ge m$. It is $0$ for $j = m, m+1$. For $j \ge m+2$ it is at most $(j-2)(j-3)/((j+2)(j+3))$, as $(j-m)/(j+m)$ and $(j-m-1)/(j+m+1)$ decrease in $m$. This is at most $((j-2)(j-1)/(j(j+1)))^2$, because

    (j-2)(j-1)^2(j+2)(j+3) - (j-3)j^2(j+1)^2 = 2j^2(j-1)^2 + 20j - 12 > 0   (j >= 1)

(formally checked in `lean/MHD2DCAP.lean`: `fourthGap`, `fourthStrict`, `fourthPower`). The product over $j = k+2, k+4, \dots, n-2$ telescopes to the claim.

(iii) $T_{n+1}$: $((n+m)/2)|y_n| = 1/(2(n+m+1))$. $T_n$: $|y_n|$. $T_{n-1}$: $|y_n|((n-m)/2 + (2m+1)n/(n+m-1)) \le |y_n|(n+3m+2)/2$, as $n \le n+m-1$. The remaining terms are $y_k$ and the coefficients in (i), $m \le k \le n-2$. By (ii), with $|S_{n-2}| = n/((n+m)(n+m+1)) < 1/n$, $(k+m)(k+m+1) \ge k(k+1)$, and $|k-m| \le k+m-1$,

    \sum |y_k| <= 2(2m+1) \Sigma,   \sum |coeff_{k-1}| <= 2m(2m+1) \Sigma,   \Sigma = (1/n) \sum k(k+1)/((n-2)^2(n-1)^2).

The sum over $k \le n-2$, $k \equiv n \pmod 2$, of $k(k+1)$ equals $p(p+1)(4p+5)/3$ for $n = 2p+2$ and $p(p+1)(4p-1)/3$ for $n = 2p+1$, both at most $n^3/6 + n^2/4$ (formally checked in `lean/MHD2DCAP.lean`: `parityStep`, `parityBoundAll`, `parityBound`). These terms carry weights at most $\nu^{-2}$ and $\nu^{-3}$ relative to $\nu^n$. Each of the four terms of $\tau$ decreases for $n \ge 3$. The finitely many columns $n < m+2$ have finite norm. QED

## 4. The Contraction and the Proof of Theorem 1

On $\mathcal{E} = \mathbb{C} \times \ell^1_\nu$ with norm $\max(\alpha_c|c|, |v|_\nu)$ let

    F(c, v) = ( \ell(v) - 1,  v + R(\cdot; c) \mathcal{T}_m v ),   \ell a functional on the first N coefficients.

**The bounds.** The verifier holds polynomials $S_\pm$ and checks $\delta_\pm := |1 - W_\pm(\bar{c})S_\pm|_\nu < 1$. By the Neumann series $W_\pm$ is invertible in $\ell^1_\nu$, with $|W^{-1}| \le s := |S|/(1-\delta)$ and $|W^{-1} - S| \le |S|\delta/(1-\delta) =: e$. So $R_0 = R(\cdot;\bar{c})$ differs from $\bar{R} = \sum S_\pm W_\pm'$ by at most $\varepsilon_R = \sum e|W'|$. As $\partial_c(W'/W) = W'/W^2$, $R_c$ differs from $\bar{R}_c = \sum S^2 W'$ by at most $\sum e(s + |S|)|W'|$. Let $A^\dagger = J_F + \pi_{\ge N}$, where $J_F$ is the compression of the derivative of $F$ at the center with $\bar{R}, \bar{R}_c$ in place of $R_0, R_c$, and $A = A_F + \pi_{\ge N}$ with a numerical midpoint matrix $A_F$. Then:

- $Y_0 \ge |A F(\bar{c}, \bar{v})|$, from the finite part, the exact polynomial tail of $\bar{v} + \bar{R}\mathcal{T}_m \bar{v}$, and $\varepsilon_R |\mathcal{T}_m \bar{v}|$.
- $Z_0 \ge |I - A_F J_F|$.
- $Z_1 \ge |A(DF(\bar{c}, \bar{v}) - A^\dagger)|$. For an input $(\gamma, h_f + h_t)$, $h_f = \pi_{<N}h$, the difference has zero scalar component ($\ell$ is finite), finite part
      \gamma \pi_{<N}(R_c - \bar{R}_c)\mathcal{T}_m \bar{v} + \pi_{<N}(R_0 - \bar{R})\mathcal{T}_m h_f + \pi_{<N}R_0 \mathcal{T}_m h_t
  and tail
      \pi_{\ge N}( \gamma R_c \mathcal{T}_m \bar{v} + R_0 \mathcal{T}_m h_f + R_0 \mathcal{T}_m h_t ).
  The last term is at most $|R_0|\tau(N)$. The term $\pi_{<N} R_0 \mathcal{T}_m h_t$ is computed explicitly for columns $N \le n < N_s$. For $n \ge N_s \ge N + \operatorname{len}(\bar{R})$, the coefficients of $\mathcal{T}_m T_n$ of index $n-1, n, n+1$ cannot reach indices below $N$ after multiplication by $\bar{R}$, so only the lower part of Lemma 3.2(iii) and $\varepsilon_R \tau(N_s)$ remain.
- $Z_2(r) r \ge |A(DF(x) - DF(\bar{x}))|$ for $|x - \bar{x}| \le r$. With $\rho = s r / \alpha_c < 1$ one has $|W(c)^{-1}| \le s/(1-\rho)$ on the ball, which bounds $R_c$ by $M_1$ and $R_{cc} = 2\sum W'/W^3$ by $M_2$, and the difference is at most
      r [ M_2(|\mathcal{T}_m \bar{v}| + |\mathcal{T}_m| r)/\alpha_c^2 + 2 M_1 |\mathcal{T}_m|/\alpha_c ].

Every quantity is computed as an exact outward dyadic bound in `verifiers/plane_mhd_verifier.py` (never using ball `!= 0` comparisons that could skip zero-straddling balls).

**Fixed point.** Assume $p(r_0) = Z_2 r_0^2 - (1 - Z_0 - Z_1)r_0 + Y_0 < 0$ and $\kappa = Z_0 + Z_1 + Z_2 r_0 < 1$ (algebraic implication formally checked in `lean/MHD2DCAP.lean`: `radiiPolynomial`). Then $|I - A DF(x)| \le \kappa$ on the closed ball of radius $r_0$, and $N(x) = x - A F(x)$ maps it into itself, since $|N(x) - \bar{x}| \le Y_0 + (Z_0 + Z_1)r_0 + Z_2 r_0^2 < r_0$. So $N$ has a unique fixed point $x^* = (c^*, v^*)$. $Z_0 < 1$ makes $A_F J_F$, hence the square matrix $A_F$, invertible. So $A$ is injective and $F(x^*) = 0$. In particular $\ell(v^*) = 1$, so $v^* \neq 0$, and the verifier checks $\operatorname{Im}\bar{c} - r_0/\alpha_c > 0$.

**Regularity.** Let $u^* = G_m^{-1} v^* \in \ell^1_\nu$, a continuous function on $[-1, 1]$. By density of polynomials $G_m u^* = v^*$ in distributions, so $u^*$ solves (7) on $(-1, 1)$. $W_\pm(\cdot; c^*)$ is invertible in $\ell^1_\nu$, hence has no zero on $[-1, 1]$, and $R$ is analytic near $[-1, 1]$. At $x = 1$, with $t = 1 - x$, the leading part of (7) is $2t u_{tt} + 2(m+1)u_t$, so the indicial exponents are $0$ and $-m$, and the same holds at $x = -1$ ($R B_m$ only adds higher-order terms). Solutions not of index $0$ are unbounded. So $u^*$ is the index-$0$ solution at both ends and is analytic near $[-1, 1]$. Also $u^*(1) \neq 0$ and $u^*(-1) \neq 0$, since an index-$0$ solution vanishing at a regular singular point is identically zero.

As $(1 - x^2)^{1/2} = 2r/(1 + r^2)$, $\chi^* e^{im\theta} = (2/(1 + r^2))^m (x_1 + ix_2)^m u^*(x(r))$, which is real-analytic on $\mathbb{R}^2$. Multiplying by $\Omega - c^*$ and $B$ gives $\phi^*$ and $a^*$. This establishes (a) up to decay. For (b), $B$ is a nonzero polynomial and $\chi^*$ is a nonzero analytic function, so $B\chi^* \not\equiv 0$.

**Decay.** Near infinity $x$ is analytic in $r^{-2}$, so $\chi^* = r^{-m} p(r^{-2})$ with $p$ analytic and $p(0) = 2^m u^*(1) \neq 0$. Hence $\phi^* = r^{-m} p_1(r^{-2})$ with $p_1(0) = -c^* p(0) \neq 0$, and $a^* = r^{-m-2l} p_2(r^{-2})$ with $p_2(0) \neq 0$. Differentiation gives the exact orders of $u^*$ and $b^*$. $D_m r^{-m-2j} = 4j(m+j) r^{-m-2j-2}$ vanishes only for $j = 0$, so the vorticity starts at $j = 1$ with $O(r^{-m-4})$ and the current at $j = l$ with exact order $r^{-m-2l-2}$. All derivatives gain one power each, so $U^* \in H^s$ for all $s$. By Section 2, $L_0 U^* = \lambda^* U^*$. QED

**Not claimed:** global maximality of $\operatorname{Re}\lambda^*$, completeness of the unstable spectrum, or continuation across $\beta$ between the 10 sampled $\beta$ values. Theorem 2 requires none of these.

## 5. Lemma 1: One Angular Mode

**Lemma 1.** Let $\Omega, B$ be smooth functions of $r^2$ with $\Omega, B, r\Omega', rB' \to 0$ at infinity. For $k \neq 0$, $L_0|_{X_k}$ is bounded and equals $M_k + K_k$, with $M_k$ skew-adjoint, $K_k$ compact, and $|K_k| \le (\sqrt{5}+1)S$, $S := |r\Omega'|_\infty + |rB'|_\infty$. Hence $\lambda - L_0|_{X_k}$ is Fredholm of index $0$ for $\operatorname{Re}\lambda \neq 0$, and in $\{\operatorname{Re}\lambda > 0\}$ the spectrum of $L_0|_{X_k}$ consists of isolated eigenvalues of finite algebraic multiplicity. Also $L_0|_{X_0} = 0$.

*Proof.* On $X_k$, $\partial_\theta$ acts on vector components with $e^{ik\theta}$ as $ik + J$, so $\bar{u}\cdot\nabla u = \Omega(iku + Ju)$. Since $\bar{u} = \Omega Jx$, $u\cdot\nabla\bar{u} = r\Omega' u_r e_\theta + \Omega Ju$, and $r u_r = -ik\phi$. Therefore

    \bar{u}\cdot\nabla u + u\cdot\nabla\bar{u} = ik\Omega u + 2\Omega Ju - ik\Omega'\phi e_\theta,
    \bar{u}\cdot\nabla b - b\cdot\nabla\bar{u} = ik\Omega b + ik\Omega' a e_\theta,

and similarly with $B$. Because $J\nabla^\perp \phi = -\nabla\phi$, $\mathbb{P}(\Omega Ju) = -\mathbb{P}(\Omega\nabla\phi) = \mathbb{P}(\Omega'\phi e_r)$. Thus

    (8)  (L_0 U)_u = -ik\mathbb{P}(\Omega u - B b) - \mathbb{P}[(\Omega'\phi - B'a)(2e_r - ik e_\theta)],
         (L_0 U)_b = -ik\mathbb{P}(\Omega b - B u) - \mathbb{P}[ik(\Omega' a - B'\phi)e_\theta].

$M_k = -ik\mathbb{P}\begin{pmatrix}\Omega & -B \\ -B & \Omega\end{pmatrix}\mathbb{P}$ is $i$ times a bounded self-adjoint operator. By (1), $|\Omega'\phi - B'a| \le S|U|/|k|$, so the remaining terms have norm at most $S\sqrt{4+k^2}/|k| + S \le (\sqrt{5}+1)S$. For compactness let $U_n \rightharpoonup 0$ weakly in $X_k$. The potentials are bounded in $H^1$ on every annulus, so by Rellich they tend to $0$ in $L^2$ there. Outside the annulus use $\Omega'\phi = (r\Omega')(\phi/r)$ with $|\phi/r| \le |u|/|k|$ and $r\Omega' \to 0$ at $r = 0$ and $\infty$. The other terms are identical. Weyl's theorem and $\sigma(M_k) \subset i\mathbb{R}$ give the Fredholm statement. Since $L_0|_{X_k}$ is bounded and $\{\operatorname{Re}\lambda > 0\}$ is connected and meets the resolvent set, the analytic Fredholm theorem gives the rest. On $X_0$ a divergence-free $L^2$ field is azimuthal, all quadratic terms in the momentum equation are gradients, and those in the induction equation cancel. QED

The splitting into a skew-adjoint part and a compact part at fixed frequency is standard and also used in Xu & Zhang (`arXiv:2407.06565v2`). It is not claimed as new.

## 6. Lemma 2: All Modes ($\sigma_{\mathrm{ess}}(L_0) \subset i\mathbb{R}$)

*Context and literature scope.* That Doppler-shifted Alfven continua are purely imaginary for axisymmetric azimuthal MHD equilibria is classical in MHD spectral theory (Hameiri, *Comm. Pure Appl. Math.* 38 (1985), 43-66; Lifschitz, *Magnetohydrodynamics and Spectral Theory*, 1989; Friedlander & Vishik 1995; Vishik & Friedlander 1998). Shvidkoy (`arXiv:math-ph/0412019`) treats essential spectra of equations advected by a single flow (including the kinematic dynamo), whereas full ideal MHD with $B \neq 0$ carries two distinct Elsasser transport velocities $\Omega \pm B$. Lemma 2 gives a short, self-contained Elsasser resonance-separation proof on $(L^2_\sigma(\mathbb{R}^2))^2$ under Hypothesis (H) below. Note that Hypothesis (H) fails for `m2_rev010` (where $B$ changes sign at $r = 1$ with nonzero shear), and Lemma 2 is **not** used in the proof of Theorem 2 (which relies only on Lemma 1).

**Hypothesis (H).** If $B(r_n) \to 0$ then $\nabla\bar{u}(r_n) \to 0$ and $\nabla\bar{b}(r_n) \to 0$.

For `pc2_mhd_beta010` / `m2_b010`, $B > 0$ on $(0, \infty)$, so $B(r_n) \to 0$ forces $r_n$ to accumulate only at $0$ and $\infty$, where $\nabla\bar{u}$ and $\nabla\bar{b}$ tend to $0$ since $\Omega(r=0) = B(r=0) = 0$ and by Lemma 0.

**Lemma 6.1 (localization).** Let $k \neq 0$, $z \in L^2_\sigma$ of mode $k$, and $g$ radial and bounded with $r g'$ bounded. Then $|k||(I-\mathbb{P})(gz)| \le |r g'|_\infty |z|$.

*Proof.* $(I-\mathbb{P})(gz) = \nabla\Psi$ with $\Psi$ of mode $k$, and $\Delta\Psi = \operatorname{div}(gz) = g' z_r$ since $\operatorname{div} z = 0$. As $k \neq 0$, $|\Psi/r| \le |\nabla\Psi|/|k| < \infty$, so $\Psi$ is a limit of $C_c^\infty(\mathbb{R}^2 \setminus \{0\})$ functions of mode $k$ in the norm $|\nabla\cdot|$. Hence $|\nabla\Psi|^2 = \langle gz, \nabla\Psi \rangle = -\langle g' z_r, \Psi \rangle = -\langle r g' z_r, \Psi/r \rangle \le |r g'|_\infty |z| |\nabla\Psi|/|k|$. QED

**Lemma 6.2 (group).** $L_0$, with domain $\{U : \sum_k |L_0 U_k|^2 < \infty\}$, generates a $C_0$-group on $(L^2_\sigma)^2$, with $|e^{tL_0}| \le e^{C_2|t|}$, $C_2 = \sup_r \max(|\nabla\bar{z}_+|, |\nabla\bar{z}_-|)$, $\bar{z}_\pm = \bar{u} \pm \bar{b}$.

*Proof.* $(L^2_\sigma)^2$ is the orthogonal sum of the invariant subspaces $X_k$. In Elsasser variables $z_\pm = u \pm b$,

    (9)   (L_0 U)_\pm = -\mathbb{P}( \bar{z}_\mp \cdot \nabla z_\pm + z_\mp \cdot \nabla \bar{z}_\pm ).

On $X_k$ transport by the divergence-free field $\bar{z}_\mp = (\Omega \mp B)Jx$ is bounded and skew-adjoint. As $|z_+|^2 + |z_-|^2 = 2|U|^2$ and the energy form in $(z_+, z_-)$ is twice that in $(u, b)$, $|\operatorname{Re}\langle L_0 U, U \rangle| \le C_2 \int |z_+||z_-|\,dx \le C_2 |U|^2$, uniformly in $k$. So $e^{tL_0|_{X_k}}$ satisfies the bound for $t \in \mathbb{R}$, and the direct sum is a strongly continuous group by density of finite sums, with generator $L_0$ on the stated domain. QED

**Lemma 2.** Assume (H) and the assumptions of Lemma 1, with $\nabla\bar{u}, \nabla\bar{b}$ bounded. For every $\delta > 0$ there is $K_\delta$ such that $|(\lambda - L_0|_{X_k})^{-1}| \le 3/\delta$ for $|k| \ge K_\delta$ and $|\operatorname{Re}\lambda| \ge \delta$. Consequently $\lambda - L_0$ is Fredholm on $(L^2_\sigma)^2$ for $\operatorname{Re}\lambda \neq 0$, so $\sigma_{\mathrm{ess}}(L_0) \subset i\mathbb{R}$. $\{|\operatorname{Re}\lambda| \ge \delta\}$ contains finitely many eigenvalues, each of finite multiplicity. The growth bound of $e^{tL_0}$ is $\max(0, s(L_0))$.

*Proof.* Let $U \in X_k$, $|U| = 1$, $F = (\lambda - L_0)U$, $\theta = |F|$. Then $|z_\pm| \le \sqrt{2}$ and $|F_\pm| \le \sqrt{2}\theta$.

(i) *Localization.* By (8), $F_\pm = (\lambda + ik\mathbb{P}(\Omega \mp B))z_\pm + (\text{terms of norm } \le (\sqrt{5}+1)S)$. Replacing $\mathbb{P}(gz)$ by $gz$ costs, by Lemma 6.1 with $g = \Omega \mp B$, at most $S|z_\pm| \le \sqrt{2}S$. With $d_\pm = |\lambda + ik(\Omega \mp B)|$ and $C_1 := 5S \ge (\sqrt{5}+1+\sqrt{2})S$,

    |d_\pm z_\pm| <= \sqrt{2}\theta + C_1,      d_+ + d_- >= 2|k||B|.

(ii) *Energy.* Pair $F_\pm$ with $z_\pm$, use (9), and add. As $\langle F_+, z_+ \rangle + \langle F_-, z_- \rangle = 2\langle F, U \rangle$ and $|\operatorname{Re}\lambda| \ge \delta$,

    2\delta <= 2\theta + 2 \int g_1 |z_+||z_-| dx,    g_1 = \max(|\nabla\bar{z}_+|, |\nabla\bar{z}_-|) <= C_2.

(iii) *Splitting.* Where $2|k||B| \ge R$,

    \int |z_+||z_-| <= (1/R) \int (d_+ + d_-)|z_+||z_-| <= (2/R)(\sqrt{2}\theta + C_1)\sqrt{2} = (4\theta + 2\sqrt{2}C_1)/R.

Where $2|k||B| < R$, $g_1 \le G(R/(2|k|))$ with $G(s) = \sup\{g_1(r) : |B(r)| < s\}$, and $\int |z_+||z_-| \le 1$. By (H), $G(s) \to 0$ as $s \to 0$. Thus

    \delta <= \theta + C_2 (4\theta + 2\sqrt{2}C_1)/R + G(R/(2|k|)).

Take $R \ge 8 C_2$ and $R \ge 8\sqrt{2} C_1 C_2 / \delta$, then $K_\delta$ with $G(R/(2K_\delta)) \le \delta/4$. This gives $\delta/2 \le (3/2)\theta$, i.e. $\theta \ge \delta/3$.

(iv) *Conclusion.* $L_0|_{X_k}$ is bounded, so large $|\lambda|$ lies in its resolvent set. On the resolvent set inside $\{\operatorname{Re}\lambda \ge \delta\}$ the resolvent norm is at most $3/\delta$ by (iii), so that set is open and closed in the half-plane and equals all of it. The same holds for $\{\operatorname{Re}\lambda \le -\delta\}$. For $\operatorname{Re}\lambda \neq 0$, $\lambda - L_0$ is the direct sum of a boundedly invertible operator on $|k| \ge K_\delta$ and finitely many Fredholm operators (Lemma 1). On each low mode $L_0$ is bounded, so eigenvalues in $\{|\operatorname{Re}\lambda| \ge \delta\}$ are finite in number. By Lemma 6.2, $L_0$ generates a $C_0$-semigroup on the high modes, and Gearhart-Pruess gives growth bound $\le \delta$ there. On the low modes $L_0$ is bounded, so growth bound and spectral bound agree. Letting $\delta \to 0$, the bound $\max(0, s(L_0))$ is attained because $e^{tL_0} = I$ on $X_0$. QED

---

# Part II. Theorem 2 (Forced 2D Hypodissipative MHD Non-Uniqueness)

## 7. Statement and Prior-Art Disclosure

*Prior-art disclosure.* The instability-driven self-similar forcing strategy originates with Albritton, Brue, & Colombo (*Ann. of Math.* 196 (2022), 415-455, `arXiv:2112.03116`, building on Vishik 2018; see also Khor, Miao, & Su `arXiv:2306.06358` for 3D fractional Navier-Stokes at critical scaling). Two published remarks closely anticipate Theorem 2:
1. **Albritton & Colombo** (*Comm. Math. Phys.* 402 (2023), 429-446, `arXiv:2209.08713`, p. 3) note explicitly that for 2D hypodissipative Navier-Stokes with $(-\Delta)^{\beta/2}$, taking the critical scaling $\alpha = \beta$ allows one to follow the strategy of Albritton-Brue-Colombo for $\beta \in (1, 2)$, i.e. $\gamma = \beta/2 \in (1/2, 1)$ -- the exact exponent range and scaling of Theorem 2.
2. **Xu & Zhang** (`arXiv:2407.06565v2`, pp. 3-4, 3D viscous-resistive MHD) remark that for an existence statement alone, one may perturbatively add a small magnetic field $\varepsilon \bar{b}$ to an unstable hydrodynamic background; the magnetic coupling is a bounded perturbation on the graph domain, the unstable eigenvalue persists, and the resulting perturbed eigenmode automatically carries both $u \neq 0$ and $b \neq 0$.

Consequently, the existence statement of Theorem 2 can also be obtained perturbatively without a computer-assisted MHD eigenvalue. Theorem 2 provides the **first explicit statement and complete self-contained proof** for forced 2D hypodissipative MHD Leray-Hopf non-uniqueness on $\gamma \in (1/2, 1)$, paired with an explicit certified background (`pc2_mhd_beta010` / `m2_b010`). Note also that the large amplitude parameter $\Theta = 1/\varepsilon$ in Step 3 is unquantified (arising from compactness/Fredholm perturbation), that the constructed forces $(f_u, f_b)$ are smooth only for $t > 0$ (singular at $t = 0$, lying in $L^1(0, T; L^2(\mathbb{R}^2))$), and that $f_b$ represents an imposed electromotive force (curl of an applied electric field).

A Leray-Hopf solution on $[0, T]$ with zero data and force $f \in L^1(0, T; L^2)$ is $V = (u, b)$, weakly continuous into $(L^2_\sigma)^2$, in $L^\infty(0, T; L^2)$ with $\Lambda^\gamma V \in L^2(0, T; L^2)$, solving (10) in distributions with $V(0) = 0$ and satisfying the energy inequality from time $0$.

**Theorem 2.** Let $\gamma \in (1/2, 1)$ and $\nu, \eta > 0$. There exist $T > 0$ and divergence-free forces $f = (f_u, f_b) \in L^1(0, T; L^2(\mathbb{R}^2))$, smooth for $t > 0$, such that

    (10)  \partial_t u + u\cdot\nabla u - b\cdot\nabla b + \nabla p + \nu(-\Delta)^\gamma u = f_u,
          \partial_t b + u\cdot\nabla b - b\cdot\nabla u + \eta(-\Delta)^\gamma b = f_b,   \operatorname{div} u = \operatorname{div} b = 0,  (u, b)(0) = 0

has two Leray-Hopf solutions $(u_1, b_1)$, $(u_2, b_2)$ on $[0, T]$, both $C^\infty$ on $(0, T] \times \mathbb{R}^2$ and satisfying the energy equality on $[0, T]$, with $u_1(t) \neq u_2(t)$ and $b_1(t) \neq b_2(t)$ for every $t \in (0, T]$, and $b_1(t) \neq 0$, $b_2(t) \neq 0$.

The proof uses only: Lemma 0; an eigenvalue of $L_0|_{X_m}$, $m \ge 2$, with positive real part (Theorem 1, `pc2_mhd_beta010` / `m2_b010`); and $B > 0$ on $(0, \infty)$.

Fix $\alpha = 2\gamma \in (1, 2)$, $\beta = 1/(2\gamma) \in (1/2, 1)$, $\kappa_0 = 2/\alpha - 1 > 0$, $\mu = \operatorname{diag}(\nu, \eta)$, $\mu_0 = \min(\nu, \eta)$. Similarity variables: $\xi = x t^{-1/\alpha}$, $\tau = \ln t$, $V(x, t) = t^{1/\alpha - 1} U(\xi, \tau)$. Write

    N(U, V) = \mathbb{P}( u_U\cdot\nabla u_V - b_U\cdot\nabla b_V,  u_U\cdot\nabla b_V - b_U\cdot\nabla u_V ),

in divergence form because all fields are divergence-free. Since $2\gamma/\alpha = 1$, the projected system (10) becomes, for a force $t^{1/\alpha - 2} F(\xi)$,

    (11)  \partial_\tau U + N(U, U) = D U + F,    D U = (1 - 1/\alpha)U + (1/\alpha)\xi\cdot\nabla U - \mu(-\Delta)^\gamma U.

## 8. Step 1: Background and Force

Let $\bar{V} = \Theta(\bar{u}, \bar{b})$ with the `pc2_mhd_beta010` / `m2_b010` fields, $\Theta > 0$ fixed in Step 3, and $V_1(x, t) = t^{1/\alpha - 1}\bar{V}(\xi)$.

- *Cancellations.* $\bar{u}\cdot\nabla\bar{u} = \Omega \partial_\theta(r\Omega e_\theta) = -r\Omega^2 e_r$, and similarly for $\bar{b}$. So the momentum terms are $-r(\Omega^2 - B^2)e_r = -\nabla p_1$ with $p_1'(r) = r(\Omega^2 - B^2)$, a smooth radial pressure (times $\Theta^2$). Both $\bar{u}\cdot\nabla\bar{b}$ and $\bar{b}\cdot\nabla\bar{u}$ equal $-r\Omega B e_r$, so their difference is $0$. Hence $N(\bar{V}, \bar{V}) = 0$.
- *Divergence.* $\operatorname{div}(\xi\cdot\nabla\bar{V}) = \xi\cdot\nabla(\operatorname{div}\bar{V}) + \operatorname{div}\bar{V} = 0$, and $(-\Delta)^\gamma$ commutes with $\operatorname{div}$.
- *Regularity.* By Lemma 0, $|D^j \bar{V}| \le C_j \langle \xi \rangle^{-3-j}$. So $\bar{V}$ and $\xi\cdot\nabla\bar{V}$ ($= O(\langle \xi \rangle^{-3})$) lie in $H^s$ for every $s \ge 0$, hence so does $(-\Delta)^\gamma\bar{V}$. For `pc2_mhd_beta010`, $|\bar{u}| = O(r^{-11})$ and $|\bar{b}|$ is exactly of order $r^{-3}$, from the exact double zero of $B$ at $x = 1$.

By (11), $V_1$ solves (10) with force $f = t^{1/\alpha - 2} F(x t^{-1/\alpha})$, $F := -D\bar{V}$, which is divergence-free and lies in $H^s$ for all $s$, so $F \in C^\infty \cap L^2$. Since $dx = t^{2/\alpha} d\xi$,

    (12)  |f(t)| = t^{2/\alpha - 2}|F|,   |V_1(t)| = t^{2/\alpha - 1}|\bar{V}|,   |\Lambda^\gamma V_1(t)|^2 = t^{4/\alpha - 3}|\Lambda^\gamma \bar{V}|^2.

The first and third are integrable at $t = 0$ exactly because $\alpha < 2$, and $|V_1(t)| \to 0$.

## 9. Step 2: The Operator $D$

**Lemma 9.1.** For $\tau \ge 0$ define, componentwise with $\mu = \nu$ or $\eta$,

    (13)  (E(\tau)U)^\wedge(k) = e^{(1 - 3/\alpha)\tau} \exp(-\mu(1 - e^{-\tau})|k|^{2\gamma}) \widehat{U}(e^{-\tau/\alpha} k).

Then $E$ is a $C_0$-semigroup on $(L^2_\sigma)^2$, commutes with $\mathbb{P}$ and with rotations, and $|E(\tau)| \le e^{-\kappa_0 \tau}$. In physical variables

    (14)  (E(\tau)U)(\xi) = e^{(1 - 1/\alpha)\tau} \int p_{\mu(e^\tau - 1)}(e^{\tau/\alpha}\xi - y) U(y)\,dy,
          p_t = \mathcal{F}^{-1} e^{-t|k|^{2\gamma}},   p_t(z) = t^{-1/\gamma} p_1(t^{-1/(2\gamma)} z).

For every $\rho \ge 0$, with $C_\rho = \sup_{q \ge 0} q^\rho e^{-q^{2\gamma}}$,

    (15)  |\Lambda^\rho E(\tau)| <= C_\rho (\mu_0(1 - e^{-\tau}))^{-\rho/(2\gamma)} e^{-\kappa_0 \tau},
    (16)  \Lambda^\rho E(\tau) = e^{\rho\tau/\alpha} E(\tau) \Lambda^\rho,    \partial_j E(\tau) = e^{\tau/\alpha} E(\tau)\partial_j.

*Proof.* *Derivation.* If $\partial_\tau U = DU$ then $V = t^{1/\alpha - 1} U(x t^{-1/\alpha}, \ln t)$ solves $V_t = -\mu(-\Delta)^\gamma V$, so $U(\tau) = e^{(1 - 1/\alpha)\tau}[e^{-(e^\tau - 1)\mu(-\Delta)^\gamma} U(0)](e^{\tau/\alpha}\cdot)$, which is (14). The Fourier transform of $f(s\cdot)$ is $s^{-2}\widehat{f}(k/s)$, and $(e^\tau - 1)|e^{-\tau/\alpha}k|^{2\gamma} = (1 - e^{-\tau})|k|^{2\gamma}$ as $2\gamma/\alpha = 1$. This gives (13).
*Semigroup.* In $E(\tau)E(\sigma)$ the exponents add to $\mu|k|^{2\gamma}[(1 - e^{-\tau}) + e^{-\tau}(1 - e^{-\sigma})] = \mu|k|^{2\gamma}(1 - e^{-\tau-\sigma})$, and the prefactors and dilations multiply.
*Bounds.* The $L^2$ norm of $e^{(1-3/\alpha)\tau}\widehat{U}(e^{-\tau/\alpha}\cdot)$ is $e^{(1-2/\alpha)\tau}|U| = e^{-\kappa_0 \tau}|U|$. Multiplying by the supremum of the multiplier gives (15). Strong continuity holds on $C_c^\infty(\mathbb{R}^2)$ in Fourier variables, and then by density.
*Commutation.* $\mathbb{P}$ has symbol $I - k k^T/|k|^2$, homogeneous of degree $0$ and hence unchanged by $k \mapsto e^{-\tau/\alpha} k$. The scalars $\nu, \eta$ act on whole vector fields $u, b$. The remaining factors are radial. (16) is read off from (13). QED

**Lemma 9.2 (generator).** Let $D_{\mathrm{gen}}$ be the generator of $E$. Then

    \mathcal{D}(D_{\mathrm{gen}}) = \{ U \in H^{2\gamma} \cap (L^2_\sigma)^2 : \xi\cdot\nabla U \in L^2 \},

$D_{\mathrm{gen}}$ is given there by the expression $D$ of (11), and $|U|_{H^{2\gamma}} \le C(|D_{\mathrm{gen}} U| + |U|)$.

*Proof.* *Core.* Let $\mathcal{C} = \mathbb{P}\mathcal{F}^{-1} C_c^\infty(\mathbb{R}^2 \setminus \{0\})$ (vector-valued, both slots). $\mathbb{P}$ is smooth away from $k = 0$, so $\mathcal{C}$ consists of the divergence-free fields with Fourier transform in $C_c^\infty(\mathbb{R}^2 \setminus \{0\})$. It is dense in $(L^2_\sigma)^2$ and invariant under (13). Differentiating (13) at $\tau = 0$ shows $\mathcal{C} \subset \mathcal{D}(D_{\mathrm{gen}})$ with $D_{\mathrm{gen}} = D$ there, because $(\xi\cdot\nabla U)^\wedge = -2\widehat{U} - k\cdot\nabla_k \widehat{U}$. By [EN, II.1.7] $\mathcal{C}$ is a core.

*Commutator identity.* For $U \in \mathcal{C}$, integrating by parts in $k$,

    (17)  \operatorname{Re}\langle \xi\cdot\nabla U, (-\Delta)^\gamma U \rangle
          = \int |k|^{2\gamma}( -2|\widehat{U}|^2 - (1/2)k\cdot\nabla|\widehat{U}|^2 )\,dk
          = (-2 + (2 + 2\gamma)/2)|\Lambda^\gamma U|^2 = (\gamma - 1)|\Lambda^\gamma U|^2 <= 0.

*Graph bound.* Pair $-Du$ with $(-\Delta)^\gamma u$, where the drift coefficient is $1/\alpha = 1/(2\gamma)$:

    \nu|(-\Delta)^\gamma u|^2 = \operatorname{Re}\langle -Du, (-\Delta)^\gamma u \rangle + (3/2 - 1/\gamma)|\Lambda^\gamma u|^2.

Since $|\Lambda^\gamma u|^2 \le |u||(-\Delta)^\gamma u|$, Young's inequality gives $|(-\Delta)^\gamma u| \le C(|Du| + |u|)$, and likewise for $b$. This extends to $\mathcal{D}(D_{\mathrm{gen}})$ because $\mathcal{C}$ is a core. For $U \in \mathcal{D}(D_{\mathrm{gen}})$ then $U \in H^{2\gamma}$, $D_{\mathrm{gen}} U = DU$ in distributions, and $\xi\cdot\nabla U = \alpha(D_{\mathrm{gen}} U - (1 - 1/\alpha)U + \mu(-\Delta)^\gamma U) \in L^2$.

*Converse.* Let $U$ be in the set on the right. Pick $\lambda > 0$ and $V = (\lambda - D_{\mathrm{gen}})^{-1}(\lambda U - DU) \in \mathcal{D}(D_{\mathrm{gen}})$. Then $Z = U - V$ lies in the same set and $\lambda Z = DZ$. As $2\gamma > 1$, $Z \in H^1$. With cutoffs $\chi(\xi/R)$, $\operatorname{Re}\int \chi_R (\xi\cdot\nabla Z)\cdot\overline{Z} = -(1/2)\int (2\chi_R + \xi\cdot\nabla\chi_R)|Z|^2 \to -|Z|^2$. Thus $\lambda|Z|^2 = (1 - 1/\alpha)|Z|^2 - (1/\alpha)|Z|^2 - |\mu^{1/2}\Lambda^\gamma Z|^2 \le -\kappa_0 |Z|^2$, forcing $Z = 0$. QED

From now on $D$ denotes the generator. Its restrictions to $X_k$ and to

    \mathcal{H} := \text{closed span of } X_k,\ k \in m\mathbb{Z}   (m\text{-fold symmetric fields}),   m = 2,

are the generators of the restricted semigroups. $\mathcal{H}$ is invariant under $N$, $L_0$, and $D$.

## 10. Step 3: An Unstable Eigenvalue for $D + \Theta L_0$

**Lemma 10.1.** Let $\lambda_0$ be an eigenvalue of $L_0|_{X_m}$, $\operatorname{Re}\lambda_0 > 0$. For all small $\varepsilon > 0$ the operator $L_0 + \varepsilon D$ on $X_m$ has an eigenvalue $\lambda_\varepsilon$, with eigenvector in $\mathcal{D}(D)$, and $\lambda_\varepsilon \to \lambda_0$ as $\varepsilon \to 0$.

*Proof.* Write $L_0|_{X_m} = M + K$ by Lemma 1. Pick a closed disc $\Delta$ around $\lambda_0$, inside $\{\operatorname{Re}\lambda \ge \delta_0 > 0\}$ and with no other point of $\sigma(L_0|_{X_m})$, which is possible as $\lambda_0$ is isolated. Let $\Gamma = \partial\Delta$.

$M + \varepsilon D$ generates a contraction semigroup on $X_m$ ($M$ is bounded and skew-adjoint), with domain $\mathcal{D}(D) \cap X_m$. So $A_\varepsilon(\lambda) := (\lambda - M - \varepsilon D)^{-1}$ and $A_0(\lambda) := (\lambda - M)^{-1}$ have norm at most $1/\operatorname{Re}\lambda \le 1/\delta_0$ on $\Delta$.

*Uniform norm convergence.* Claim: $\sup_{\lambda \in \Delta}|A_\varepsilon(\lambda)K - A_0(\lambda)K| \to 0$. The set $S = \{A_0(\lambda)Ku : \lambda \in \Delta, |u| \le 1\}$ is precompact, being contained in the image of the compact set $\Delta \times \overline{K(\text{unit ball})}$ under the jointly continuous map $(\lambda, v) \mapsto A_0(\lambda)v$. Given $h > 0$ choose $g_1, \dots, g_J \in \mathcal{D}(D) \cap X_m$ (dense) whose $h$-balls cover $S$. For $\lambda \in \Delta$ and $|u| \le 1$ pick $g_j$ within $h$ of $A_0(\lambda)Ku$. With $C_D = \sup_\Delta |\lambda - M|$, $|Ku - (\lambda - M)g_j| \le C_D h$, and

    A_\varepsilon(\lambda)(\lambda - M)g_j - g_j = \varepsilon A_\varepsilon(\lambda) D g_j.

Hence $|A_\varepsilon(\lambda)Ku - A_0(\lambda)Ku| \le 2C_D h/\delta_0 + (\varepsilon/\delta_0)\max_j |D g_j|$. Let $\varepsilon \to 0$, then $h \to 0$.

*Characteristic values.* $F_\varepsilon(\lambda) = I - A_\varepsilon(\lambda)K$ is analytic near $\Delta$, a compact perturbation of $I$, for $\varepsilon \ge 0$. We have $\lambda - L_0 = (\lambda - M)F_0(\lambda)$. So $F_0$ is invertible on $\Delta$ except at $\lambda_0$, where $\ker F_0(\lambda_0) = \ker(\lambda_0 - L_0) \neq 0$. By the analytic Fredholm theorem $\lambda_0$ is a characteristic value of finite positive multiplicity. If for some $\varepsilon_n \to 0$ all $F_{\varepsilon_n}(\lambda)$, $\lambda \in \Delta$, were invertible, then $F_{\varepsilon_n}^{-1}$ would be analytic in $\Delta$ and uniformly bounded on $\Gamma$ by some $C$ independent of $n$. By the maximum principle $|F_{\varepsilon_n}(\lambda_0)^{-1}| \le C$. As $F_{\varepsilon_n}(\lambda_0) \to F_0(\lambda_0)$ in norm, $F_0(\lambda_0)$ would be invertible, a contradiction. The disc can be taken arbitrarily small, so $\lambda_\varepsilon \to \lambda_0$.

*Domain.* $F_\varepsilon(\lambda_\varepsilon)$ is Fredholm of index $0$ and not invertible, so there is $u \neq 0$ with $u = A_\varepsilon(\lambda_\varepsilon)Ku \in \mathcal{D}(M + \varepsilon D) = \mathcal{D}(D) \cap X_m$, and applying $\lambda_\varepsilon - M - \varepsilon D$ gives $(L_0 + \varepsilon D)u = \lambda_\varepsilon u$. QED

Fix such an $\varepsilon$ with $\operatorname{Re}\lambda_\varepsilon > 0$, put $\Theta = 1/\varepsilon$ and

    L := D + \Theta L_0 = \Theta(L_0 + \varepsilon D),   which has the eigenvalue \Theta\lambda_\varepsilon with positive real part on X_m \subset \mathcal{H}.

By (9) and (11), $\Theta L_0 U = -N(\bar{V}, U) - N(U, \bar{V})$.

## 11. Step 4: The Semigroup of $L$ and Its Essential Growth Bound

Write $L_1 := \Theta L_0$, so $L_1 U = \mathbb{P}(\sum_j A_j \partial_j U + A_0 U)$ with smooth matrix coefficients $|\partial^i A_j| \le C\langle \xi \rangle^{-3-i}$, $|\partial^i A_0| \le C\langle \xi \rangle^{-4-i}$ (Lemma 0). So $L_1$ maps $H^{r+1}$ to $H^r$ for all $r \ge 0$. All spaces below are intersected with $\mathcal{H}$.

*Note.* $E(s) = e^{sD}$ is not norm-continuous for $s > 0$ (dilating thin Fourier annuli produces disjoint supports), so $D$ does not generate an analytic semigroup, and compactness of the Duhamel integral requires proving norm continuity of $L_1 e^{sD}$ directly.

**Lemma 11.1.** (i) $|L_1 e^{sD}| \le C_B(s^{-\beta} + 1)e^{-\kappa_0 s}$, $s > 0$. (ii) $L_1 e^{sD}$ is compact for $s > 0$. (iii) $s \mapsto L_1 e^{sD}$ is $C^1$ in operator norm on $(0, \infty)$.

*Proof.* (i) (15) with $\rho = 0, 1$ gives $|\nabla e^{sD}| \le C(1 - e^{-s})^{-\beta} e^{-\kappa_0 s}$.
(ii) By (15) with $\rho = 2$, $e^{sD}$ is bounded from $L^2$ to $H^2$. Multiplication by a continuous coefficient vanishing at infinity is compact from $H^1$ to $L^2$ (Rellich on balls plus small tail), and $\mathbb{P}$ is bounded.
(iii) For $U_0 \in \mathcal{C}$ let $V = e^{sD} U_0 \in \mathcal{C}$. Then $\partial_s L_1 V = L_1 DV$. Because $A_j \partial_j(\xi\cdot\nabla V) = A_j \partial_j V + \sum_l (A_j \xi_l)\partial_l \partial_j V$ with $|A_j||\xi| = O(\langle\xi\rangle^{-2})$ and $|A_0||\xi| = O(\langle\xi\rangle^{-3})$, we have $|L_1 DV| \le C|V|_{H^{2\gamma+1}} + C|V|_{H^2} \le C(s)|U_0|$ with $C(s)$ locally bounded on $(0, \infty)$ by (15). In $D^2 V$ the drift enters at most twice, and $|A_j||\xi|^2 = O(\langle\xi\rangle^{-1})$ remains bounded (using $(-\Delta)^\gamma(\xi\cdot\nabla V) = \xi\cdot\nabla((-\Delta)^\gamma V) + 2\gamma(-\Delta)^\gamma V$), so $|L_1 D^2 V| \le C'(s)|U_0|$ in the same way. By density $L_1 e^{sD}$ is norm-$C^1$. QED

**Lemma 11.2 (Dyson-Phillips).** Put $S_0(\tau) = e^{\tau D}$ and $S_{n+1}(\tau) = \int_0^\tau S_n(\tau - s) L_1 e^{sD}\,ds$. Then

    (18)  S_{n+1}(\tau) = \int_0^\tau e^{(\tau - s)D} L_1 S_n(s)\,ds,

$\sum S_n$ converges in operator norm, uniformly on bounded intervals, and $S = \sum S_n$ is a $C_0$-semigroup with generator $L = D + L_1$, $\mathcal{D}(L) = \mathcal{D}(D)$. It satisfies

    (19)  e^{\tau L} = e^{\tau D} + \int_0^\tau e^{(\tau - s)L} L_1 e^{sD}\,ds = e^{\tau D} + \int_0^\tau e^{(\tau - s)D} L_1 e^{sL}\,ds.

*Proof.* Both formulas for $S_n$ equal the simplex integral over $0 < s_1 < \dots < s_n < \tau$ of $e^{(\tau - s_n)D} L_1 e^{(s_n - s_{n-1})D}\cdots L_1 e^{s_1 D}$, which converges absolutely by Lemma 11.1(i). For $\tau \le 1$ the bound $|L_1 e^{sD}| \le 2C_B s^{-\beta}$ and the Beta integral give by induction

    (20)  |S_n(\tau)| <= (2C_B \Gamma(1-\beta))^n \tau^{n(1-\beta)} / \Gamma(n(1-\beta) + 1).

In general choose $\omega > 0$ with $q = \int_0^\infty e^{-\omega s}|L_1 e^{sD}|\,ds < 1$. Then $|e^{-\omega\tau} S_n(\tau)| \le q^n$, so the series converges in norm uniformly on $[0, T]$ and $|S(\tau)| \le e^{\omega\tau}/(1-q)$. Each $S_n$ is strongly continuous, hence so is $S$. For $\operatorname{Re}\lambda > \omega$ the Laplace transform of $S_n$ is $R(\lambda, D)(L_1 R(\lambda, D))^n$ with $|L_1 R(\lambda, D)| \le q$, so the transform of $S$ is $R(\lambda, D)(I - L_1 R(\lambda, D))^{-1} = (\lambda - D - L_1)^{-1}$ with domain $\mathcal{D}(D)$. By [ABHN] $S$ is a $C_0$-semigroup with generator $D + L_1$ on $\mathcal{D}(D)$. Summing the two recursions gives (19). For the second identity, by the simplex formula $|L_1 S_n(s)|$ is bounded by the $(n+1)$-fold convolution power of $|L_1 e^{sD}|$, so $\sum_n L_1 S_n(s)$ converges in operator norm with an integrable bound on bounded intervals; commuting $L_1$ past $\sum_n S_n(s)$ to identify $\sum_n L_1 S_n(s) = L_1 e^{sL}$ is justified because $L_1$ is closable on $(L^2_\sigma)^2$ (it has a densely defined formal adjoint on $\mathbb{P}C_c^\infty$), and independently because $\sum_n S_n(s)$ converges in $H^1$ for $s > 0$ (proved directly from (18) in Lemma 13.1 below). QED

**Lemma 11.3.** $e^{\tau L} - e^{\tau D}$ is compact for $\tau \ge 0$. With $a := s(L)$ on $\mathcal{H}$, $\omega_{\mathrm{ess}}(L) \le -\kappa_0 < 0 < a = \omega_0(L)$, the set $\sigma(L) \cap \{\operatorname{Re}\lambda > -\kappa_0/2\}$ consists of finitely many eigenvalues of finite multiplicity, $a$ is attained, and $|e^{\tau L}| \le C_\delta e^{(a+\delta)\tau}$ for every $\delta > 0$.

*Proof.* In the first formula of (19) consider $J(s) = e^{(\tau-s)L} L_1 e^{sD}$ on $[h, \tau]$. $T(s) = L_1 e^{sD}$ is norm-continuous and compact there, so $\{T(s)U : s \in [h, \tau], |U| \le 1\}$ is precompact. Strong continuity of the semigroup is uniform on precompact sets, hence $J$ is norm-continuous on $[h, \tau]$, so $\int_h^\tau J$ is a norm limit of Riemann sums of compact operators, hence compact. As $h \to 0$ it converges in norm to $\int_0^\tau J$, since $|J(s)| \le C s^{-\beta}$ is integrable (Voigt's argument [V]). Compact perturbations preserve the essential spectral radius, so $r_{\mathrm{ess}}(e^{\tau L}) = r_{\mathrm{ess}}(e^{\tau D}) \le e^{-\kappa_0 \tau}$. By [EN, IV.2], $\omega_0(L) = \max(\omega_{\mathrm{ess}}(L), s(L))$, and for $w > \omega_{\mathrm{ess}}(L)$ the half-plane $\{\operatorname{Re}\lambda \ge w\}$ contains finitely many spectral points, all eigenvalues of finite multiplicity. By Step 3, $s(L) > 0$. QED

## 12. Step 5: Every Maximal Mode Carries Both Fields

**Lemma 12.1 (smoothing first).** If $\eta \in \mathcal{D}(L)$ and $L\eta = \lambda\eta$, then $\eta \in H^s$ for every $s$.

*Proof.* $\eta \in \mathcal{D}(D) \subset H^{2\gamma}$. As $(\lambda - D)\eta = L_1\eta$, differentiating $e^{-\lambda s} e^{sD}\eta$ gives

    \eta = e^{-\lambda} e^D \eta + \int_0^1 e^{-\lambda s} e^{sD} L_1 \eta\,ds.

The first term lies in every $H^s$ by (15). Let $\eta \in H^{r+1}$, $r \ge 0$, and $e_1 = \gamma - 1/2 > 0$. By (16),

    |\Lambda^{r+1+e_1} e^{sD} L_1\eta| = e^{rs/\alpha}|\Lambda^{1+e_1} e^{sD} \Lambda^r L_1\eta| <= C s^{-(1+e_1)/(2\gamma)}|\eta|_{H^{r+1}},   0 < s <= 1,

and $(1+e_1)/(2\gamma) = (\gamma+1/2)/(2\gamma) < 1$. Thus $\eta \in H^{r+1+e_1}$. Starting from $r + 1 = 2\gamma$ and iterating proves the claim. QED

**Lemma 12.2.** Let $L\eta = \lambda\eta$ on $\mathcal{H}$ with $\operatorname{Re}\lambda = a$. Replacing $\eta$ by a nonzero angular component, $\eta \in X_k$ with $k \in m\mathbb{Z}$ and $|k| \ge 2$. Then $\eta_u \neq 0$ and $\eta_b \neq 0$.

*Proof.* $L$ commutes with rotations, so the projections onto $X_k$ commute with $L$ and some component is a nonzero eigenvector. On $X_0$, $L_0 = 0$ and $|e^{\tau L}| = |e^{\tau D}| \le e^{-\kappa_0 \tau}$, incompatible with $a > 0$, so $k \neq 0$. By Lemma 12.1 $\eta$ is smooth.

*Case $\eta_b = 0$.* The induction equation is linear in $b$ apart from $\Theta(L_0(u, 0))_b$, so that term vanishes. It equals $\nabla^\perp(ik\Theta B\phi e^{ik\theta})$. As $k \neq 0$, $B\phi = 0$, and $B > 0$ on $(0, \infty)$ gives $\phi = 0$, contradiction.

*Case $\eta_u = 0$.* The momentum equation reduces to $\mathbb{P}(\bar{b}\cdot\nabla b + b\cdot\nabla\bar{b}) = 0$. Its curl is $ik(B D_k a - q_B a)e^{ik\theta} = 0$ on $(0, \infty)$. On $(0, \infty)$, where $B > 0$, set $\chi = a/B$ and $w = \chi/r = a/(rB)$. From (5), with $\chi' - \chi/r = rw'$,

    (21)  r^2(B D_k a - q_B a) = (r^3 B^2 w')' - (k^2 - 1) r B^2 w = 0.

Let $\zeta_R \in C_c^\infty(0, \infty)$ be $1$ on $[1/R, R]$, $0$ outside $[1/R^2, R^2]$, with $|r\zeta_R'| \le C/\ln R$. Multiplying (21) by $\zeta_R^2 \bar{w}$ and integrating by parts gives (with Young's inequality)

    \int \zeta_R^2 B^2 ( (1/2) r^3 |w'|^2 + (k^2 - 1) r |w|^2 )\,dr
      <= 2 \int (\zeta_R')^2 r^3 B^2 |w|^2\,dr
       = 2 \int (r\zeta_R')^2 |a|^2 / r\,dr <= 2C^2(\ln R)^{-2} |b_r|^2 / (2\pi k^2) -> 0,

where $r^3 B^2 |w|^2 = r|a|^2$ cancels $B^2$ identically, and $b_r = -(ik/r)a e^{ik\theta}$. As $k^2 - 1 \ge 3$ and $B > 0$, monotone convergence gives $w = 0$, so $a = 0$, contradiction. QED

Fix from now on $\lambda$ with $\operatorname{Re}\lambda = a$ and $\eta \in X_k$ as in Lemma 12.2.

## 13. Step 6: Short-Time Smoothing of $e^{sL}$ and the Nonlinear Trajectory

Because $\partial_j E(s) = e^{s/\alpha} E(s)\partial_j$ introduces a factor $e^{s/\alpha}$, we use commutation only on $(0, 1]$ (where $e^{s/\alpha}$ is bounded) and combine with the $L^2$ growth bound for $s \ge 1$ via $e^{sL} = e^L e^{(s-1)L}$, avoiding any $+1/\alpha$ shift in the exponential growth rate.

**Lemma 13.1.** For $0 < s \le 1$: $|e^{sL}|_{L^2 \to H^1} \le C_1 s^{-\beta}$ and $|e^{sL}|_{H^1 \to H^2} \le C_2 s^{-\beta}$. Hence $|e^L|_{L^2 \to H^2} < \infty$. For every $\delta > 0$,

    (22)  |e^{sL}|_{L^2 \to H^2} <= C'_\delta e^{(a+\delta)s}  (s >= 1),
          |e^{sL}|_{H^1 \to H^2} <= C''_\delta (s^{-\beta} + 1) e^{(a+\delta)s}  (s > 0).

Moreover $e^{sL}$ restricts to a $C_0$-semigroup on $H^2$.

*Proof.* Let $0 < s \le 1$. By (15), $|e^{sD}|_{L^2 \to H^1} \le C s^{-\beta}$. By (16), $|\partial_i \partial_j e^{sD} F| = e^{s/\alpha}|\partial_i e^{sD}\partial_j F| \le C e^{1/\alpha} s^{-\beta}|F|_{H^1}$, so $|e^{sD}|_{H^1 \to H^2} \le C s^{-\beta}$. As $L_1$ maps $H^1 \to L^2$ and $H^2 \to H^1$, for $(Y, Z) = (L^2, H^1)$ or $(H^1, H^2)$ we have

    |e^{sD}|_{Y \to Z} <= C s^{-\beta},    |e^{sD} L_1|_{Z \to Z} <= C s^{-\beta}.

Applying (18) and induction with $b = 1 - \beta > 0$ avoids any a priori integrability assumption on $|e^{rL}U_0|_Z$:

    |S_n(s)|_{Y \to Z} <= C (C \Gamma(b))^n (\Gamma(b)/\Gamma((n+1)b)) s^{(n+1)b - 1},

since $\int_0^s (s - r)^{b-1} r^{(n+1)b - 1}\,dr = s^{(n+2)b - 1}\Gamma(b)\Gamma((n+1)b)/\Gamma((n+2)b)$. The series sum is at most $C' s^{b-1} = C' s^{-\beta}$. The partial sums applied to $U_0$ are bounded in $Z$ and converge in $L^2$ to $e^{sL} U_0$, so $e^{sL} U_0 \in Z$ with the same bound.

At $s = 1/2$, $|e^L|_{L^2 \to H^2} \le |e^{L/2}|_{H^1 \to H^2}|e^{L/2}|_{L^2 \to H^1} \le C_1 C_2 4^\beta$. For $s \ge 1$, $e^{sL} = e^L e^{(s-1)L}$ and Lemma 11.3 give

    |e^{sL} U_0|_{H^2} <= |e^L|_{L^2 \to H^2} C_\delta e^{(a+\delta)(s-1)}|U_0| <= C'_\delta e^{(a+\delta)s}|U_0|.

Combining with the short-time bound yields (22). Finally, $e^{sD}$ is strongly continuous on $H^2$ by (13); moreover, from (16) we have the non-singular uniform bound $|S_0(r)|_{H^2 \to H^2} \le e^{2/\alpha}$ on $0 \le r \le 1$, which together with $|e^{(s-r)D} L_1|_{H^2 \to H^2} \le C (s-r)^{-\beta}$ in (18) gives $|S_n(s)|_{H^2 \to H^2} \le e^{2/\alpha} (C\Gamma(b))^n s^{nb}/\Gamma(nb + 1)$ for $n \ge 1$, hence $|\sum_{n \ge 1} S_n(s)|_{H^2 \to H^2} \le C s^{1-\beta} \to 0$ as $s \to 0+$. Thus $e^{sL}$ is strongly continuous on $H^2$. QED

**Proposition 13.2.** Let $U^{\mathrm{lin}}(\tau) = \operatorname{Re}(e^{\lambda\tau}\eta)$. There exist $T_0 \le 0$ and $U^{\mathrm{per}} \in C((-\infty, T_0]; H^2)$, real and $m$-fold symmetric, with $|U^{\mathrm{per}}(\tau)|_{H^2} \le C e^{2a\tau}$ and

    (23)  U^{\mathrm{per}}(\tau) = -\int_{-\infty}^\tau e^{(\tau - s)L} N(U, U)(s)\,ds,    U = U^{\mathrm{lin}} + U^{\mathrm{per}}.

*Proof.* $H^2(\mathbb{R}^2)$ is an algebra and $N$ is in divergence form, so $|N(U, V)|_{H^1} \le C_N |U|_{H^2}|V|_{H^2}$. Let $M_1 = |\eta|_{H^2} < \infty$ (Lemma 12.1), $T_0 \le 0$, $\delta = a/2$, and let $Y$ be the space of $W \in C((-\infty, T_0]; H^2)$ with $|W|_Y = \sup_{\tau \le T_0} e^{-3a\tau/2}|W(\tau)|_{H^2} < \infty$. Let $\Phi(W)$ be the right side of (23) with $U = U^{\mathrm{lin}} + W$. For $|W|_Y \le 1$, $|N(U, U)(s)|_{H^1} \le C_N(M_1 + 1)^2 e^{2as}$, and by (22)

    |\Phi(W)(\tau)|_{H^2} <= C e^{2a\tau} \int_0^\infty (s^{-\beta} + 1) e^{(a+\delta-2a)s}\,ds = C_3 e^{2a\tau},

finite because $a + \delta < 2a$. Similarly $|N(U, U) - N(\tilde{U}, \tilde{U})|_{H^1} \le C(M_1 + 1)e^{5as/2}|W - \tilde{W}|_Y$ gives $|\Phi(W) - \Phi(\tilde{W})|_Y \le C_4 e^{a T_0}|W - \tilde{W}|_Y$. For $T_0$ sufficiently negative, $\Phi$ maps the unit ball of $Y$ into itself and contracts. Continuity of $\Phi(W)$ in $H^2$ follows after substituting $s \mapsto \tau - s$ by Lemma 13.1 and dominated convergence. $L$ and $N$ are real and preserve $\mathcal{H}$. The fixed point satisfies $|U^{\mathrm{per}}(\tau)|_{H^2} \le C_3 e^{2a\tau}$. QED

## 14. Step 7: Return to Physical Variables and Conclusion

Let $T = e^{T_0}$ and, for $0 < t \le T$,

    W(x, t) = t^{1/\alpha - 1} U(x t^{-1/\alpha}, \ln t),    V_2 = V_1 + W.

Since $U^{\mathrm{per}}$ is only known to lie in $H^2$ (not necessarily $\xi\cdot\nabla U^{\mathrm{per}} \in L^2$), energy estimates are performed directly in physical variables.

**Lemma 14.1.** With $A = \mu(-\Delta)^\gamma$ and $G = -(N(V_1, W) + N(W, V_1) + N(W, W))$, $W \in C((0, T]; H^2)$, $G \in C((0, T]; H^1)$, and for $0 < t_0 \le t \le T$,

    (24)  W(t) = e^{-(t - t_0)A} W(t_0) + \int_{t_0}^t e^{-(t - s)A} G(s)\,ds.

*Proof.* Continuity follows from Proposition 13.2 and strong continuity of dilations on $H^s$. By (23) and $L\eta = \lambda\eta$, for $\tau_0 \le \tau \le T_0$,

    U(\tau) = e^{(\tau - \tau_0)L} U(\tau_0) + \int_{\tau_0}^\tau e^{(\tau - s)L} g(s)\,ds,    g = -N(U, U).

Insert the second formula of (19) and apply Fubini (all kernels are integrable by Lemma 13.1). The terms containing $L_1$ collect to $\int_{\tau_0}^\tau e^{(\tau - r)D} L_1[e^{(r-\tau_0)L}U(\tau_0) + \int_{\tau_0}^r e^{(r-s)L}g(s)\,ds]\,dr$, yielding

    (25)  U(\tau) = e^{(\tau - \tau_0)D} U(\tau_0) + \int_{\tau_0}^\tau e^{(\tau - s)D} (L_1 U + g)(s)\,ds.

By (14), for $t \ge s' > 0$ and any $G_1 \in L^2$,

    t^{1/\alpha - 1}[e^{(\ln t - \ln s')D} G_1](t^{-1/\alpha}x)
      = [e^{-(t - s')A}( s'^{1/\alpha - 1} G_1(s'^{-1/\alpha}\cdot) )](x),

since $t^{1/\alpha - 1}(t/s')^{1 - 1/\alpha} = s'^{1/\alpha - 1}$ and the heat time $t/s' - 1$ at scale $s'^{1/\alpha}$ becomes $t - s'$ because $2\gamma/\alpha = 1$. Putting $s = \ln s'$, $ds = ds'/s'$ in (25) transforms the integrand into $s'^{1/\alpha - 2}(L_1 U + g)(s'^{-1/\alpha} x, \ln s') = G(s')$. QED

**Smoothness.** On $[t_0, T]$, $W \in C([t_0, T]; H^2) \subset C([t_0, T]; \mathcal{D}(A))$ (as $2\gamma < 2$) and $G \in C([t_0, T]; L^2)$. From (24), $(W(t+h) - W(t))/h \to -AW(t) + G(t)$ in $L^2$ as $h \to 0+$, and the limit is continuous in $t$, so $W \in C^1([t_0, T]; L^2)$ and $\partial_t W = -AW + G$. Hence $V_2 \in C([t_0, T]; H^2) \cap C^1([t_0, T]; L^2)$ solves (10) with the same $f$ as $V_1$. If $W \in C((0, T]; H^s)$ ($s \ge 2$), then $G \in C((0, T]; H^{s-1})$. Fixing $t_0 = a_0/2$ uniformly on each compact subinterval $[a_0, T] \subset (0, T]$ in (24) and using $|\Lambda^{1+e_1} e^{-(t-s)A}| \le C (t-s)^{-(1+e_1)/(2\gamma)}$ (integrable for $e_1 = \gamma - 1/2 > 0$) together with smoothing of $e^{-(t-t_0)A} W(t_0)$ for $t - t_0 \ge a_0/2 > 0$ gives $W \in C([a_0, T]; H^{s+e_1})$ immediately by dominated convergence, and hence $W \in C((0, T]; H^s)$ for all $s \ge 2$. $V_1 \in C^\infty((0, T]; H^s)$ for all $s$ by Lemma 0, and repeatedly differentiating $\partial_t W = -AW + G$ gives $W \in C^\infty((0, T]; H^s)$ for all $s$. Therefore $V_1, V_2 \in C^\infty((0, T] \times \mathbb{R}^2)$, and $f = \partial_t V_1 + A V_1$ is smooth for $t > 0$.

**Energy equality.** Let $V$ be $V_1$ or $V_2$. For $t \ge t_0 > 0$, pairing (10) with $V$ is legitimate as $V \in C^1([t_0, T]; L^2) \cap C([t_0, T]; H^2)$. For divergence-free $H^2$ fields $\langle u\cdot\nabla u, u \rangle = \langle u\cdot\nabla b, b \rangle = 0$ and $\langle b\cdot\nabla b, u \rangle + \langle b\cdot\nabla u, b \rangle = 0$. Hence

    (1/2)|V(t)|^2 + \int_{t_0}^t |\mu^{1/2}\Lambda^\gamma V|^2\,ds = (1/2)|V(t_0)|^2 + \int_{t_0}^t \langle f, V \rangle\,ds.

As $|\bar{V} + U(\tau)|_{H^2}$ is bounded for $\tau \le T_0$, scaling as in (12) gives $|V(t)| \le C t^{2/\alpha - 1} \to 0$, $|\Lambda^\gamma V|^2 \le C t^{4/\alpha - 3} \in L^1(0, T)$, and $|f||V| \le C t^{4/\alpha - 3} \in L^1(0, T)$. Letting $t_0 \to 0$ yields the exact energy equality on $[0, t]$ for every $t \le T$. Also $V \in C([0, T]; L^2)$ with $V(0) = 0$. For a test field supported in $[0, T)$, the boundary term at $t_0$ tends to $0$ and all terms are integrable ($|V|^2 \le C t^{4/\alpha - 2}$), so $V$ is a Leray-Hopf solution.

**The solutions differ.** $\eta_u \in X_k$ (first slot), $k \neq 0$, and $\overline{\eta_u} \in X_{-k} \perp X_k$. Thus for every real $s$,

    |\operatorname{Re}(e^{is}\eta_u)|^2 = (1/4)(|\eta_u|^2 + |\overline{\eta_u}|^2 + 2\operatorname{Re}(e^{2is}\langle \eta_u, \overline{\eta_u} \rangle)) = |\eta_u|^2 / 2,

and likewise for $\eta_b$. With $\tau = \ln t$,

    |u_2(t) - u_1(t)| >= t^{2/\alpha - 1}( t^a |\eta_u|/\sqrt{2} - C t^{2a} ),
    |b_2(t) - b_1(t)| >= t^{2/\alpha - 1}( t^a |\eta_b|/\sqrt{2} - C t^{2a} ).

By Lemma 12.2 both are positive for $0 < t \le T$ after decreasing $T_0$. Finally $b_1 = t^{1/\alpha - 1}\Theta\bar{b}(\xi) \neq 0$ and $|b_2(t)| \ge t^{2/\alpha - 1}(\Theta|\bar{b}| - C t^a) > 0$, again after decreasing $T_0$. QED

**Continuation past $T$.** $f \in L^1_{\mathrm{loc}}([0, \infty); L^2)$ and $V_1$ is a global solution on $(0, \infty)$ with energy equality. Since $V_2(T) \in L^2$, $V_2$ can be continued by a global Leray-Hopf solution starting at time $T$ (satisfying the energy equality up to $T$ and in general only the energy inequality for $t > T$). No smoothness or energy equality is claimed past $T$, and the cases $\gamma = 1$, $\gamma \le 1/2$, and unforced MHD are not covered.

---

# Part III. Theorem 3a: Purely Magnetic Resistive Tearing on the Disk

## 15. Setting, Lineage, and Statement

*Lineage and novelty scope.* The resistive tearing instability of current-carrying equilibria is classical (Furth, Killeen, & Rosenbluth, *Phys. Fluids* 6 (1963), 459-484; Coppi, Greene, & Johnson, *Nucl. Fusion* 6 (1966), 101-117; Gibson & Whiteman, *Plasma Phys.* 10 (1968), 1101-1104; Freidberg, *Ideal Magnetohydrodynamics*, Plenum 1987, Ch. 8-9, pp. 235-320 / *Ideal MHD*, Cambridge 2014, Ch. 8-9, pp. 255-350). The variational method characterizing real viscous-resistive growth rates via a monotone functional and certifying instability by trial functions originates with **Barston** (*Phys. Fluids* 12 (1969), 2162-2174; *J. Fluid Mech.* 42 (1970), 97-109; *Phys. Fluids* 15 (1972), 462-470) and **Tasso** (*Plasma Phys.* 17 (1975), 1131-1134); see also **Sun & Hu** (*The fastest tearing mode of a resistive current sheet*, Zenodo DOI `10.5281/zenodo.25663108`, Dec 26, 2026) for a closely related variational functional on a planar current sheet, and **Choi** (`arXiv:2609.14366`) for a compact self-adjoint reduction in 2D inertial MHD. Note candidly that paywalled full texts of Barston (1969, 1970, 1972), Tasso (1975), and Gibson & Whiteman (1968) were not inspected in full. Our contribution in Theorem 3a is restricted to: (a) the symmetrized constant-resistivity variational pencil $T(\lambda)$ on the unit disk for the constant-$V = \kappa^2$ Bessel equilibrium (with the prefactor $\lambda + \eta\kappa^2$ symmetrizing the constant-resistivity form), and (b) the rigorous Arb-certified uniform instability region $\nu\eta \le 4 \times 10^{-5}$ and four pointwise growth lower bounds for $\kappa = 7, m = 2$.

Let $\mathbb{D}$ be the unit disk, $\bar{u} \equiv 0$, $\bar{b} = J_1(\kappa r) e_\theta$, $\kappa > 0$. Then $B = J_1(\kappa r)/r$, the current is $\kappa J_0(\kappa r)$, and $q_B = -\kappa^2 B$. The field is maintained by the steady imposed electromotive force $f_b = -\eta\Delta\bar{b} = \eta\kappa^2\bar{b}$ with a radial pressure. For a **single fixed azimuthal mode $m \ge 2$**, let $\phi, a$ be stream and flux potentials with $\phi = i\psi$. All functions of mode $m$ on $\mathbb{D}$ are regarded as radial profiles times $e^{im\theta}$, $|\cdot|$ and $\langle \cdot, \cdot \rangle$ are those of $L^2(\mathbb{D})$, and $D_m$ is the Laplacian on mode $m$. The eigenvalue problem is

    (26)  \lambda(-D_m)\psi + \nu D_m^2 \psi = m B H a,     \lambda a + m B \psi = \eta D_m a,     H := -D_m - \kappa^2,

with $a(1) = 0$ (perfect conductor), $\psi(1) = 0$, and either no-slip $\psi'(1) = 0$ or stress-free $\Delta\psi(1) = 2\psi'(1)$. The first equation is the curl of the momentum equation, equivalent to it on the simply connected disk. $H$ is self-adjoint on $H^2 \cap H^1_0$ (mode $m$) with lowest eigenvalue $j_{m,1}^2 - \kappa^2$, where $j_{m,1}$ is the first positive zero of $J_m$ (eigenfunction $J_m(j_{m,1} r)$).

For $\lambda \ge 0$, $a \in H^1_0$ and $\psi \in H^2 \cap H^1_0$ let

    (27)  Q_\lambda[a, \psi] = |\nabla a|^2 - \kappa^2 |a|^2 + (\kappa^2 + \lambda/\eta)( |a - B\psi|^2 + (\eta/m^2)(\lambda|\nabla\psi|^2 + \nu V[\psi]) ),
          V[\psi] = |\Delta\psi|^2 \text{ (no-slip)},   V[\psi] = |\Delta\psi|^2 - 2\int_{\partial\mathbb{D}}|\partial_n\psi|^2 \text{ (stress-free)}.

The two forms $V$ agree on $H^2_0$.

**Theorem 3a.** Fix a **single azimuthal mode $m \ge 2$**, $\nu, \eta > 0$, and either wall condition (no-slip or stress-free).
(i) *(Modewise stability threshold)* If $\kappa \le j_{m,1}$, every eigenvalue of (26) **in mode $m$** has $\operatorname{Re}\lambda < 0$. (This is a modewise bound for the fixed mode $m$, not stability of the full equilibrium across all azimuthal modes; for example $j_{1,1} \approx 3.8317 < j_{2,1} \approx 5.1356$, so the $m = 2$ statement does not exclude $m = 1$ instability when $\kappa \in (j_{1,1}, j_{2,1}]$.)
(ii) If $Q_{\lambda_1}[a, \psi] < 0$ for some $\lambda_1 \ge 0$, $a \in H^1_0$, $\psi \in H^2_0$ (mode $m$), there is a real eigenvalue $\lambda^* > \lambda_1$ whose eigenfunction has $\psi \neq 0$ and $a \neq 0$.
(iii) If $\kappa > j_{m,1}$, there is $p > 0$ such that mode $m$ is unstable whenever $\nu\eta \le p$.
(iv) *(Arb-certified bounds)* For $\kappa = 7$, $m = 2$, and both walls: $\lambda^* > 0.088474$, $0.091730$, $0.024126$, $0.143986$ at $(\nu, \eta) = (3\times 10^{-3}, 3\times 10^{-3})$, $(10^{-3}, 10^{-3})$, $(10^{-4}, 10^{-4})$, $(10^{-5}, 10^{-3})$, and $\lambda^* > 0$ for all $\nu, \eta > 0$ with $\nu\eta \le 4\times 10^{-5}$.
(v) If $\eta = 0$ and $\nu \ge 0$, no eigenvalue in mode $m$ has $\operatorname{Re}\lambda > 0$, for every smooth radial $B$. Thus the instability in (iii) and (iv) requires nonzero resistivity.

## 16. The Stress-Free Form (Ferrero-Gazzola-Weth Coercivity Constant)

**Lemma 16.1 (Ferrero, Gazzola, & Weth, *Analysis* 25 (2005), Theorem 1.3).** For $\psi \in H^2 \cap H^1_0(\mathbb{D})$ of azimuthal mode $m \ge 1$ and $u = \nabla^\perp \psi$, with $D(u)$ the symmetric gradient,

    (28)  |\Delta\psi|^2 - 2\int_{\partial\mathbb{D}} |\partial_n\psi|^2 = 2\int_{\mathbb{D}} |D(u)|^2 >= \frac{m}{m+1} |\Delta\psi|^2,

with equality in the last step for $\psi = r^m(1 - r^2)$.

*Attribution.* The sharp constant $m/(m+1)$ and extremal $r^m(1 - r^2)$ are due to Ferrero, Gazzola, & Weth (*Analysis* 25 (2005), 315-343, Theorem 1.3, DOI `10.1524/anly.2005.25.4.315`), where the biharmonic Steklov eigenvalues on the unit ball in $\mathbb{R}^n$ are $d_k = n + 2(k-1)$ with eigenfunctions $(1 - |x|^2)\psi_k$ ($n = 2$, degree $m$ gives $d = 2m + 2$ and $1 - 2/d = m/(m+1)$). We include the brief radial proof below for self-containment.

*Proof.* By density take $\psi$ smooth. $2|D(u)|^2 = |\nabla u|^2 + \partial_i u_j \partial_j u_i$ and $|\nabla u| = |D^2\psi|$. On $\partial\mathbb{D}$, $u = \psi_r e_\theta$, so $\int_{\mathbb{D}} \partial_i u_j \partial_j u_i = \int_{\partial\mathbb{D}} (u\cdot\nabla u)\cdot n = -\int_{\partial\mathbb{D}} |\psi_r|^2$. Also $\int(|\Delta\psi|^2 - |D^2\psi|^2) = \int_{\partial\mathbb{D}} (\Delta\psi\,\partial_n\psi - \partial_n\nabla\psi\cdot\nabla\psi) = \int_{\partial\mathbb{D}} |\psi_r|^2$, because $\Delta\psi = \psi_{rr} + \psi_r$ on $\partial\mathbb{D}$. Adding gives the equality. For the bound let $g = \Delta\psi = D_m\psi$ radially. Since $r^m$ is $D_m$-harmonic and $\psi(1) = 0$, $\int_0^1 r^{m+1} g\,dr = \psi'(1)$. By Cauchy-Schwarz $|\psi'(1)|^2 \le (1/(2m+2))\int_0^1 r|g|^2\,dr$. Thus $2\int_{\partial\mathbb{D}}|\psi_r|^2 = 4\pi|\psi'(1)|^2 \le (1/(m+1))|\Delta\psi|^2$. Equality holds iff $g \propto r^m$, i.e. $\psi \propto r^m(1 - r^2)$. QED

Rigid rotation ($m = 0$) is excluded. Since $|\Delta\psi|$ is equivalent to the $H^2$ norm on $H^2 \cap H^1_0$, $V$ is coercive for both walls. For $\lambda \ge 0$ the closed form $\lambda|\nabla\psi|^2 + \nu V[\psi]$ on $W = H^2_0$ or $W = H^2 \cap H^1_0$ (mode $m$) defines a self-adjoint operator $K_\lambda \ge c\nu$ with compact inverse. By Green's formula $\langle D_m^2 \psi, \chi \rangle = V[\psi, \chi] + \int_{\partial\mathbb{D}} (2\psi_r - \Delta\psi)\overline{\chi_r}$, so $\Delta\psi = 2\psi_r$ is the natural boundary condition, $\mathcal{D}(K_\lambda) \subset H^4$ with the stated wall conditions, and $K_\lambda = \lambda(-D_m) + \nu D_m^2$.

## 17. The Self-Adjoint Pencil

Let $G_\lambda = m^2 B K_\lambda^{-1} B$, bounded, self-adjoint, $\ge 0$, and

    T(\lambda) = H + (\lambda + \eta\kappa^2)(\eta + G_\lambda)^{-1},   domain H^2 \cap H^1_0,   \lambda >= 0.

**Lemma 17.1 (equivalence).** For $\lambda \ge 0$, $a \neq 0$ solves $T(\lambda)a = 0$ iff $(a, \psi)$ with $\psi = m K_\lambda^{-1} B H a$ solves (26). In that case $\psi \neq 0$, and $a, \psi$ are smooth on the closed disk.

*Proof.* If (26) holds then $K_\lambda \psi = m B H a$, and $\eta D_m a = -\eta(H + \kappa^2)a$ turns the second equation into $(\lambda + \eta\kappa^2)a + (\eta + G_\lambda)H a = 0$; apply $(\eta + G_\lambda)^{-1}$. Conversely, if $T(\lambda)a = 0$ with $a \in H^2 \cap H^1_0$, then $B H a \in L^2$, $\psi := m K_\lambda^{-1} B H a \in \mathcal{D}(K_\lambda)$ satisfies the wall conditions and the first equation, and applying $\eta + G_\lambda$ gives the second. If $\psi = 0$ then $\eta D_m a = \lambda a$ with $\lambda \ge 0$, impossible for $a \neq 0$ with $a(1) = 0$. Smoothness follows by bootstrapping $D_m a = (\lambda a + m B\psi)/\eta \in H^2$ and $K_\lambda \psi \in H^2$. QED

**Lemma 17.2 (continuity).** $\lambda \mapsto (\eta + G_\lambda)^{-1}$ is norm-continuous on $[0, \infty)$.

*Proof.* $K_{\lambda_1}^{-1} - K_{\lambda_2}^{-1} = (\lambda_2 - \lambda_1) K_{\lambda_1}^{-1}(-D_m) K_{\lambda_2}^{-1}$. Here $|K_\lambda^{-1}| \le 1/(c\nu)$, and coercivity gives $|D_m K_\lambda^{-1} f| \le C'|f|$ uniformly in $\lambda \ge 0$, so $|G_{\lambda_1} - G_{\lambda_2}| \le C''|\lambda_1 - \lambda_2|$. Using $(\eta + G_1)^{-1} - (\eta + G_2)^{-1} = (\eta + G_1)^{-1}(G_2 - G_1)(\eta + G_2)^{-1}$ and $|(\eta + G)^{-1}| \le 1/\eta$ concludes the proof. QED

**Lemma 17.3 (completing the square).** For $a \in L^2$ and $\lambda \ge 0$,

    \min_{\psi \in W} ( |a - B\psi|^2 + (\eta/m^2)\langle K_\lambda\psi, \psi \rangle ) = \eta\langle (\eta + G_\lambda)^{-1} a, a \rangle.

Hence $\langle T(\lambda)a, a \rangle = \min_{\psi \in W} Q_\lambda[a, \psi]$ for $a \in H^1_0$ in the form sense.

*Proof.* The functional is strictly convex and coercive on $W$. Its minimizer satisfies $\psi = (m^2/\eta)K_\lambda^{-1} B y$ with $y = a - B\psi$, so $y + G_\lambda y/\eta = a$, i.e. $y = \eta(\eta + G_\lambda)^{-1} a$. The minimum is $|y|^2 + \langle B y, \psi \rangle = \langle y, y + B\psi \rangle = \langle y, a \rangle$. Multiply by $\kappa^2 + \lambda/\eta$. QED

**Proof of Theorem 3a(ii).** $H^2_0 \subset W$ for both walls and the forms agree there. So $\langle T(\lambda_1)a, a \rangle \le Q_{\lambda_1}[a, \psi] < 0$ and the lowest eigenvalue $t(\lambda)$ of $T(\lambda)$ is negative at $\lambda_1$. $T(\lambda)$ is a bounded self-adjoint perturbation of $H$, hence has compact resolvent, and $t$ is continuous by Lemma 17.2. $K_\lambda \ge K_0$ gives $0 \le G_\lambda \le G_0$, hence $T(\lambda) \ge -\kappa^2 + (\lambda + \eta\kappa^2)/(\eta + |G_0|) > 0$ for large $\lambda$. Therefore $t(\lambda^*) = 0$ for some $\lambda^* > \lambda_1$, and Lemma 17.1 applies. QED

**Proof of Theorem 3a(iii).** Take $a = J_m(j_{m,1} r)$, so $\langle H a, a \rangle = (j_{m,1}^2 - \kappa^2)|a|^2 < 0$. $G_0 = \Gamma/\nu$ with $\Gamma = m^2 B (K_0/\nu)^{-1} B$ independent of $\nu, \eta$. $\Gamma$ is injective since $B$ is nonzero and real-analytic. By the spectral theorem $\kappa^2 \langle (1 + \Gamma/(\nu\eta))^{-1} a, a \rangle \to 0$ as $\nu\eta \to 0$ and is nondecreasing in $\nu\eta$. So $\langle T(0)a, a \rangle < 0$ for $\nu\eta \le p$, and (ii) applies with $\lambda_1 = 0$. QED

**Proof of Theorem 3a(i).** Let (26) hold in mode $m$ with $\lambda \in \mathbb{C}$, $(a, \psi) \neq 0$. Pairing the first equation with $\psi$ and the second with $Ha$ and adding real parts cancels the coupling terms $m\langle Ha, B\psi \rangle$ and $m\langle B\psi, Ha \rangle$:

    \operatorname{Re}\lambda ( |\nabla\psi|^2 + |\nabla a|^2 - \kappa^2 |a|^2 ) = -\nu V[\psi] - \eta( |D_m a|^2 - \kappa^2 |\nabla a|^2 ).

If $\kappa \le j_{m,1}$, then $|\nabla a|^2 \ge j_{m,1}^2 |a|^2$ and $|\nabla a|^2 \le |D_m a||a| \le |D_m a||\nabla a|/j_{m,1}$, so both magnetic brackets are $\ge 0$. If $\psi \neq 0$, the left bracket is positive and $V[\psi] > 0$ by (28), so $\operatorname{Re}\lambda < 0$. If $\psi = 0$, the second equation is $\lambda a = \eta D_m a$, so $\lambda \le -\eta j_{m,1}^2 < 0$. QED

**Proof of Theorem 3a(iv).** `verifiers/tearing_variational_cert.py --check` evaluates $Q_\lambda$ for $a = r^2 A(r^2)$, $\psi = r^2 F(r^2)$ with exact dyadic rational polynomials $A, F$ archived in `certs/tearing/tearing_certs.json`, checking $A(1) = F(1) = F'(1) = 0$ in exact `fmpq` arithmetic so $a \in H^1_0$ and $\psi \in H^2_0$. $B$ is replaced by 60 terms of its Taylor series; the ratio condition $(\kappa/2)^2/(61 \cdot 62) < 0.0033 < 1/2$ is asserted, giving remainder $\le 3.3 \times 10^{-100}$, incorporated via the triangle inequality in $|a - B\psi|$. All 9 trial pairs certify $Q_{\lambda_1}/|a|^2 < 0$ in 60-dps Arb arithmetic (including $-0.16415$, $-0.21881$, $-0.15558$, $-0.26344$ for the four pointwise pairs and $-0.92181$ at $\nu\eta = 4\times 10^{-5}$). Since $Q_0$ depends on $(\nu, \eta)$ only through $\nu\eta$ and is nondecreasing in it, this certifies $\lambda^* > 0$ for all $\nu, \eta > 0$ with $\nu\eta \le 4\times 10^{-5}$. QED

## 18. Proof of Theorem 3a(v): No Growth Without Resistivity

**Identity.** Let $B$ be a smooth radial function, $\psi \in H^1_0$ of mode $m \ge 1$, $w = \psi/r$. By (5) (pointwise algebraic completion of the square formally checked in `lean/MHD2DCAP.lean`: `magneticSquare`, `magneticField`), $r^2(B D_m(B\psi) - q_B B\psi) = (r^3 B^2 w')' - (m^2 - 1) r B^2 w$. Multiplying by $\bar{w}$ and integrating over $(0, 1)$ (boundary terms vanish by $\psi(1) = 0$ and regularity at $r = 0$, extended by density) gives

    (29)  -\langle B D_m(B\psi) - q_B B\psi, \psi \rangle = 2\pi \int_0^1 B^2 ( r^3 |(\psi/r)'|^2 + (m^2 - 1) r |\psi/r|^2 )\,dr =: q[\psi] >= 0.

**Exclusion.** Let $\eta = 0$, $\nu \ge 0$, $\operatorname{Re}\lambda > 0$. The second equation gives $a = -m B\psi/\lambda$. If $\psi = 0$ then $a = 0$, so $\psi \neq 0$. Pairing $\lambda(-D_m)\psi + \nu D_m^2 \psi = -m(B D_m a - q_B a)$ with $\psi$, inserting $a$, multiplying by $\lambda$, and applying (29) gives

    \lambda^2 |\nabla\psi|^2 + \lambda\nu V[\psi] + m^2 q[\psi] = 0,

where $|\nabla\psi|^2 > 0$, $V[\psi] \ge 0$ by (28), and $q[\psi] \ge 0$. A real quadratic with positive leading coefficient and nonnegative lower coefficients has no root with $\operatorname{Re}\lambda > 0$. Contradiction. At $\nu = 0$ this gives $\lambda^2 \le 0$. QED
