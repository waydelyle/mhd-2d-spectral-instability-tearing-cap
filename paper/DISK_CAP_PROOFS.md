# Complete Proof and Methodology: Theorem 3b (Finite-Dissipation Disk MHD CAP)

## Result

**Four `VERIFIED_PASS` enclosures.** For each polynomial background below and each of the two velocity boundary conditions (stress-free and no-slip), there exists an unstable eigenpair of the forced viscous-resistive incompressible 2D MHD equilibrium on the unit disk $\mathbb{D}$. Both perturbation fields are provably nonzero. In all four cases the azimuthal mode is $m = 2$, viscosity and resistivity are $\nu = \eta = 10^{-3}$, the Chebyshev weight is $\rho = 11/10$, and the magnetic boundary is a perfect conductor ($a(1) = 0$). The closed intervals below round the exact certified dyadic endpoints outwards:

| Profile and wall | Certified $\operatorname{Re}\lambda^*$ | Certified $\operatorname{Im}\lambda^*$ |
|---|---|---|
| Shear, stress-free | `[0.225635165646495727768, 0.225635165646495727771]` | `[-0.050186933013777225594, -0.050186933013777225591]` |
| Shear, no-slip | `[0.101496953769371888193, 0.101496953769371888196]` | `[-0.046454654969873629436, -0.046454654969873629433]` |
| Tearing, stress-free | `[0.065234092212856837392679769416463577955, 0.065234092212856837392679769416463577958]` | **exactly 0** (provably real) |
| Tearing, no-slip | `[0.049168979442885821171596534247329739947, 0.049168979442885821171596534247329739950]` | **exactly 0** (provably real) |

The background fields are $\bar{u} = r\Omega(r)e_\theta$ and $\bar{b} = rB(r)e_\theta$. With $x = 2r^2 - 1 \in [-1, 1]$:

- **Magnetized shear:** $\Omega(x) = (1 - x^2)^6$ and $B(x) = (1 - x^2)^2 / 10$.
- **Purely magnetic tearing:** $\Omega \equiv 0$ and $B(r) = (1 - 7r^2/2)(1 - r^2)^2 = (-3 - x + 11x^2 - 7x^3)/16$. The double zero at $r = 1$ gives vanishing background current at the conducting wall. This polynomial profile is independent of the Bessel equilibrium studied in Theorem 3a.

The equilibria are maintained by steady forcing $f_u = -\nu\Delta\bar{u}$ and imposed electromotive force $f_b = -\eta\Delta\bar{b}$, with a radial pressure balancing centripetal and Lorentz terms. The backgrounds satisfy both velocity wall conditions and the conducting magnetic boundary condition. The theorem establishes linear spectral instability at these four parameter points; it makes no claim of spectral maximality, completeness, or nonlinear non-uniqueness at ordinary viscosity.

The raw JSON certificates are archived in `certs/disk/`, exact rational physical polynomials in `certs/reference_data/disk_exact_polynomials.json`, and standalone verifiers in `verifiers/disk_mhd_verifier.py`, `verifiers/disk_tail_audit.py`, `verifiers/disk_radial_check.py`, and `verifiers/disk_exact_residuals.py`.

## 1. Reduction from the Disk PDE to a Compact-Perturbation System

Take stream and flux potentials $\phi(r) e^{\lambda t + im\theta}$ and $a(r) e^{\lambda t + im\theta}$, with fields $\nabla^\perp$ of the potentials. Put $D_m = \partial_{rr} + r^{-1}\partial_r - m^2/r^2$, $\omega = D_m \phi$, $j = D_m a$, and $q_F = F_{rr} + 3 F_r / r$. The curl of the momentum equation and the scalar induction equation give

    \lambda \omega + i m (\Omega \omega - q_\Omega \phi - B j + q_B a) = \nu D_m \omega,
    \lambda a + i m (\Omega a - B \phi) = \eta j.

A curl-free residual in momentum is a pressure gradient on the simply connected disk, and there is no spatial constant in scalar induction for $m \neq 0$. Both potentials vanish at $r = 1$. No-slip imposes $\phi_r(1) = 0$; vanishing tangential stress imposes $\phi_{rr}(1) - \phi_r(1) = 0$, equivalently $\omega(1) = 2\phi_r(1)$. Induction gives $j(1) = 0$ on the conducting wall.

Set $\phi = r^m f(x)$ and $a = r^m g(x)$ with $x = 2r^2 - 1$. Differentiation gives $D_m(r^m g) = r^m P_m g$ where $P_m = 8(1+x)\partial_{xx} + 8(m+1)\partial_x$ and $q_F = P_1 F$. Let $h = P_m f$, $w = P_m h$, and $y = P_m g$. Let $G$ invert $P_m$ with $(Ga)(1) = 0$ on regular solutions. With $b = m + 1$,

    (Ga)'(x) = (1/8) \int_0^1 t^{b-1} a(-1 + t(1+x))\,dt,

by an integrating factor (excluding the singular homogeneous derivative proportional to $(1+x)^{-b}$). In particular $|(Ga)'(1)| \le \|a\|_1 / (8b)$, where $\|\cdot\|_1$ is the unweighted Chebyshev $\ell^1$ norm. Since $G(1) = (x-1)/(8b)$, setting $d = (G^2 w)'(1)$ yields

    g = G y,   h = G w + k,   f = G h,
    k = -8b d  (no-slip),   k = 8b d/(b-1)  (stress-free).

Indeed $f'(1) = d + k/(8b)$, and the curved stress-free wall requires $k = 8 f'(1)$. Thus $|k| \le \|Gw\|_1$ in either case. Throughout, $\|a\|_\rho = \sum_{n \ge 0} |a_n| \rho^n$ is a Banach algebra with constant $1$ for $\rho \ge 1$. For $\rho > 1$ the series and its derivatives converge on Bernstein ellipses, and since $r^m e^{im\theta}$ is a Cartesian polynomial, the reconstructed eigenfields are analytic across the origin.

## 2. Explicit Unconditional $O(1/N^2)$ Inverse Tail Bound

For $b = m + 1 \ge 3$, $N \ge b + 1$, $\rho \ge 1$, define

    t(N, \rho) = (2/N^2) [ \rho/16 + 1/8 + N/(16(N-1)) + (2b-1)/(4(2b-2)) ].

**Proposition.** $\|G \pi_{\ge N}\|_{\ell^1_\rho \to \ell^1_\rho} \le t(N, \rho)$ for every such $N$.

*Proof.* For $a = T_n$, write $p = (Ga)'$ and $S_k = 2\sum_{j > k} j p_j$. From $(1+x)T_j' = j T_j + 2j \sum'_{k < j} T_k$ (half weight at $k = 0$), we obtain $p_n = 1/(8(n+b))$, $S_{n-1} = 2n p_n$, and

    p_k = -w_k S_k / (k+b),   S_{k-1} = S_k (b-k)/(k+b),   w_0 = 1/2,\ w_k = 1 \text{ for } k > 0.

For $n \ge b + 1$ the recurrence terminates at $k = b$, with exact solution on $b \le k \le n-1$:

    p_k = (-1)^{n-k} C_n R(k),   R(k) = \prod_{i=1-b}^{b-1} (k+i),   C_n = 1 / [4 \prod_{i=1}^b (n^2 - i^2)].

Integrating $g = Ga$ gives $g_j = (p_{j-1} - p_{j+1})/(2j)$ for $j \ge 2$, $g_1 = p_0 - p_2/2$, $g_0 = -\sum_{j \ge 1} g_j$. For $1 \le j \le n-2$, factoring $R(j+1) - R(j-1)$ leaves $(j+b)(j+b-1) - (j-b)(j-b+1) = 2(2b-1)j$ (formally checked in `lean/MHD2DCAP.lean`: `diskCancellation`). Thus

    |g_j| = (2b-1) C_n \prod_{i=2-b}^{b-2} (j+i).

The first nonzero index is $b - 1$. Telescoping the rising factorial sum (formally checked in `lean/MHD2DCAP.lean`: `firstFactor`, `risingSum`, `diskTelescoping`) yields

    \sum_{j=1}^{n-2} |g_j|
      = (2b-1) C_n \prod_{s=n-b}^{n+b-3} s / (2b-2)
      = (2b-1) n / [4(2b-2)(n+b-2)(n+b-1)(n+b)]
      <= (2b-1) / [4(2b-2) n^2].

At the top indices, $|p_{n-1}|/p_n = 2n/(n+b-1) \le 2$ gives $|p_{n-2}| \le 2 p_n$ with $p_{n-2}, p_n \ge 0$, so $|p_{n-2} - p_n| \le p_n$ and

    |g_{n-1}| <= 1/[16 n(n-1)],   |g_n| <= 1/(8 n^2),   |g_{n+1}| <= 1/(16 n^2).

Dividing by $\rho^n$ leaves at most a factor $\rho$ on index $n+1$, and the constant term $g_0$ costs at most a second copy of the sum. Thus $\|G T_n\|_\rho / \rho^n \le t(n, \rho)$, which decreases in $n$. QED

`verifiers/disk_tail_audit.py` independently verifies $P_m(G T_n) = T_n$, $(G T_n)(1) = 0$, the cancellation identity, the telescoping finite sum, and the tail bound at weights $\rho \in \{1, 11/10, 3/2\}$ in exact `fmpq` arithmetic for all $0 \le n \le 500$ and $m \in \{2, 3\}$ (0 violations; largest observed ratio below $0.494$).

## 3. Block-Triangular Pre-Projection Inversion and Radii-Polynomial Contraction

Let $L = \lambda + i m \Omega$. Left-multiplying the momentum and induction residuals by the exact block-triangular inverse of $H = \begin{pmatrix} \nu I & i m B \\ 0 & \eta I \end{pmatrix}$ prior to any finite projection yields

    F(\lambda, w, y) = (\ell(w) - 1, \; w + U, \; y + V),
    V = (-L g + i m B f)/\eta,
    U = (-L h + i m q_\Omega f - i m q_B g - i m B V)/\nu.

This cancels $i m B y$ identically so both operators are compact, with no smallness condition on $B/\nu$. We use the weighted sum norm $\alpha|\lambda| + \theta\|w\|_\rho + \|y\|_\rho$ with $\alpha = 1$, $\theta = 10^{-3}$, and linear normalization

- **Shear cases:** $\ell(w) = w_7 = 1$ (7th Chebyshev coefficient of $w = P_m^2 f$),
- **Tearing cases:** $\ell(w) = -i w_9 = 1$ (9th Chebyshev coefficient of $w = P_m^2 f$).

With finite truncation $N = 96$ per field and explicit near-tail split $M = 245$, `verifiers/disk_mhd_verifier.py` recomputes all bounds $Y_0, Z_0, Z_1, Z_2, \kappa, p(R)$ in 80-decimal Arb/Acb ball arithmetic from exact rational inputs, checking exact outward dyadic endpoints before every inequality. The contraction radius is $R = 10^{-21}$ for the shear cases and $R = 10^{-39}$ for the tearing cases:

| Case ($\nu = \eta = 10^{-3}, m = 2, \rho = 1.1$) | $Y_0$ (up) | $Z_0$ (up) | $Z_1, \kappa$ (up) | $Z_2$ (up) | $p(R)$ (up) | $\|f^*\|_\rho$ (lo) | $\|g^*\|_\rho$ (lo) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `shear_stressfree` | `5.51e-22` | `5.0e-75` | `0.0627` | `1.80e5` | `-3.86e-22` | `1.96e-4` | `2.02e-5` |
| `shear_noslip` | `7.45e-22` | `3.5e-75` | `0.0617` | `1.62e5` | `-1.93e-22` | `2.07e-4` | `2.31e-5` |
| `tear_stressfree` | `9.61e-41` | `9.0e-74` | `0.0157` | `1.31e5` | `-8.88e-40` | `1.82e-4` | `7.81e-4` |
| `tear_noslip` | `9.66e-41` | `5.0e-74` | `0.0146` | `1.01e5` | `-8.88e-40` | `1.65e-4` | `9.06e-4` |

The certified eigenfunction enclosures satisfy $\|f^* - \bar{f}\|_\rho \le 2 G_0^2 R / \theta$ and $\|g^* - \bar{g}\|_\rho \le G_0 R$, bounding the unfactored physical potentials uniformly on $\mathbb{D}$.

**Exact real-eigenvalue proof for $\Omega \equiv 0$.** When $\Omega \equiv 0$, the isometric involution $(\lambda, w, y) \mapsto (\bar{\lambda}, -\bar{w}, \bar{y})$ preserves $F = 0$, the normalization $-i w_9 = 1$, and the closed ball of radius $R$ around the exact center (which has $\operatorname{Im}\bar{\lambda} = 0$, purely imaginary $\bar{w}$, and purely real $\bar{y}$ verified in exact rational arithmetic). By Banach fixed-point uniqueness in the complex ball, the exact solution is fixed by the involution, proving $\operatorname{Im}(\lambda^*) = 0$ identically.

## 4. Normalized Linear Flux Amplitude at $r_s$, Ideal-Induction Exclusion, and Physical Checks

For both purely magnetic tearing cases ($\Omega \equiv 0$, $B(r) = (1 - 7r^2/2)(1 - r^2)^2$), the background field reverses sign at $r_s = \sqrt{2/7}$. Under the certificate's linear eigenfunction normalization $\ell(w) = -i w_9 = 1$, exact rational evaluation of the center polynomial $\bar{a}(r) = r^2 \bar{g}(2r^2 - 1)$ at $r_s$ minus $(2/7)$ times the certified error bound on $g^*$ yields the strictly positive **normalized linear magnetic flux perturbation amplitude**:

- `tear_stressfree`: $|a^*(r_s)| > 4.8197 \times 10^{-5}$ (under normalization $-i w_9 = 1$),
- `tear_noslip`: $|a^*(r_s)| > 5.3107 \times 10^{-5}$ (under normalization $-i w_9 = 1$).

At $r = r_s$, the linearized induction equation reduces to $\lambda^* a^*(r_s) = \eta j^*(r_s)$, so a nonzero linear flux perturbation amplitude at the reversal radius requires $\eta > 0$. (These are normalized linear eigenfunction amplitudes; no nonlinear reconnection or island formation is proved.)

By contrast, when $\eta = 0$ and $\Omega \equiv 0$ (for any $\nu \ge 0$ and either wall), the exact radial energy identity $\lambda^2 E + \nu\lambda D_v + m^2 Q = 0$ with $E > 0$, $D_v \ge 0$ (via Ferrero-Gazzola-Weth 2005 Theorem 1.3 for stress-free walls), and $Q \ge 0$ (via the radial square completion formally checked in `lean/MHD2DCAP.lean`: `magneticSquare`, `magneticField`) excludes any eigenvalue with $\operatorname{Re}\lambda > 0$.

`verifiers/disk_radial_check.py` (60-dps evaluation on 104 radii) and `verifiers/disk_exact_residuals.py` (exact rational uniform Chebyshev sup-norms on $[0, 1]$) independently verify the physical PDEs and wall conditions:

| Case | Mesh vorticity (up) | Mesh induction (up) | Uniform vorticity (up) | Uniform induction (up) | Wall current (up) |
|---|---:|---:|---:|---:|---:|
| `shear_stressfree` | `2.06e-26` | `5.28e-30` | `3.75e-26` | `9.96e-30` | `6.09e-27` |
| `shear_noslip` | `2.94e-26` | `7.62e-30` | `4.92e-26` | `1.47e-29` | `8.17e-27` |
| `tear_stressfree` | `8.04e-45` | `1.83e-49` | `8.45e-45` | `2.11e-49` | `1.83e-46` |
| `tear_noslip` | `8.19e-45` | `2.43e-49` | `8.58e-45` | `2.77e-49` | `2.43e-46` |
