# Rigorous Computer-Assisted Proofs of 2D Incompressible MHD Spectral Instability, Resistive Tearing Modes, and Forced Hypodissipative Leray-Hopf Non-Uniqueness

**Author:** Wayde Lyle (Independent, Isle of Man; ORCID: `0009-0002-3379-4540`)

This repository contains the complete manuscript, analytical PDE proofs, exact rational/Arb certificates, standalone `python-flint` verifiers, and standalone Lean 4.37.1 structural formalization for four interconnected results on the two-dimensional incompressible magnetohydrodynamics (2D MHD) equations on $\mathbb{R}^2$ and the unit disk $\mathbb{D}$.

---

## Summary of Main Results

1. **Theorem 1 (Whole-Plane $\mathbb{R}^2$ 2D Ideal MHD Unstable Eigenpairs -- 14 Certificates Covering 12 Distinct Eigenpairs, 11 Magnetized):**
   Using the exact compactification $x = (r^2 - 1)/(r^2 + 1) \in [-1, 1]$, the Elsasser logarithmic-derivative split of the Hain-Lust / Howard-Gupta operator, and a closed-form Chebyshev inverse $\mathcal{T}_m = \mathcal{B}_m \mathcal{G}_m^{-1}$ with an unconditional fourth-power $O(1/N)$ tail bound in $\ell^1_\nu(T)$, `verifiers/plane_mhd_verifier.py` verifies **14 certificates covering 12 distinct unstable eigenpairs (11 magnetized)** (`pc1_euler_beta0`/`m2_b000` and `pc2_mhd_beta010`/`m2_b010` certify the same 2 modes at different resolutions/precisions). The suite samples **10 $\beta$ values along the Howard-Gupta stabilization branch** ($\beta = 0$ through $0.414$, $m = 2$), plus a reversed-field vortex (`m2_rev010`) and an $m = 3$ magnetized vortex (`m3_k10_b010`), with phase-speed radii down to $r_c = 9 \times 10^{-13}$ and physical-space PDE residuals $\le 5.4 \times 10^{-16}$ on the four tightest profiles across both the 80-point logarithmic radial grid and the 11-point physical-space grid $r \in \{0.1, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 2.0, 3.0, 5.0, 10.0\}$.

2. **Theorem 3b (Finite-Dissipation Disk 2D MHD Eigenpair Enclosures at $\nu = \eta = 10^{-3}$ -- 4/4 `VERIFIED_PASS`):**
   Using $x = 2r^2 - 1$, pre-projection block-triangular inversion of the diffusive-magnetic coupling matrix, and an unconditional $O(1/N^2)$ inverse tail bound, `verifiers/disk_mhd_verifier.py` certifies four unstable eigenpairs on $\mathbb{D}$ at $\nu = \eta = 10^{-3}$, $m = 2$, $\rho = 1.1$:
   - Stress-free and no-slip magnetized shear modes (ball radius $10^{-21}$, $\kappa < 0.063$).
   - Stress-free and no-slip purely magnetic resistive tearing modes ($\bar{u} \equiv 0$, **provably real** $\operatorname{Im}(\lambda^*) = 0$, ball radius $10^{-39}$, $\kappa < 0.016$, uniform exact rational residuals $\le 8.58 \times 10^{-45}$), with strictly positive **normalized linear magnetic flux perturbation amplitudes** $|a^*(r_s)| > 4.8197 \times 10^{-5}$ (stress-free) and $|a^*(r_s)| > 5.3107 \times 10^{-5}$ (no-slip) at $r_s = \sqrt{2/7}$ under the linear normalization $\ell(w) = -i w_9 = 1$, contrasted with an exact energy exclusion proving no growing mode exists at $\eta = 0$ for any $\nu \ge 0$.

3. **Theorem 2 (Forced 2D Hypodissipative MHD Leray-Hopf Non-Uniqueness, $\gamma \in (1/2, 1)$):**
   For every $\gamma \in (1/2, 1)$ and $\nu, \eta > 0$, lifting the certified `pc2_mhd_beta010`/`m2_b010` eigenpair to critical self-similar variables ($\alpha = 2\gamma$) produces divergence-free forces $(f_u, f_b) \in L^1(0, T; L^2(\mathbb{R}^2))$, smooth for $t > 0$ (singular at $t = 0$; $f_b$ is an imposed electromotive force, and the large scaling factor $\Theta$ is unquantified), admitting two Leray-Hopf solutions $(u_1, b_1)$ and $(u_2, b_2)$ from zero initial data, both $C^\infty$ for $t > 0$ with exact energy equality down to $t = 0$, satisfying $u_1(t) \neq u_2(t)$ and $b_1(t) \neq b_2(t)$ for all $t \in (0, T]$.
   *Literature disclosure:* Building on Albritton, Brue, & Colombo (*Ann. of Math.* 2022, `arXiv:2112.03116`), Vishik (2018), and Khor, Miao, & Su (`arXiv:2306.06358`), Albritton & Colombo (`arXiv:2209.08713`, p. 3) already remark that the critical scaling $\alpha = \beta$ works for $\beta = 2\gamma \in (1, 2)$, and Xu & Zhang (`arXiv:2407.06565v2`, pp. 3-4) note that a perturbative magnetic-field extension from an unstable hydrodynamic background suffices for existence. Theorem 2 provides the first explicit statement and complete self-contained proof for forced 2D hypodissipative MHD Leray-Hopf non-uniqueness on $\gamma \in (1/2, 1)$ with a certified background. We also prove Lemma 2 ($\sigma_{\mathrm{ess}}(L_0) \subset i\mathbb{R}$ under Hypothesis (H), contextualized against Hameiri 1985, Lifschitz 1989, and Shvidkoy `math-ph/0412019`; not used in Theorem 2).

4. **Theorem 3a (Variational Self-Adjoint Pencil CAP for Purely Magnetic Resistive Tearing on $\mathbb{D}$):**
   For $\bar{u} \equiv 0$, $\bar{b} = J_1(\kappa r) e_\theta$ and a **single fixed azimuthal mode $m \ge 2$** (using the sharp curved-wall coercivity constant $m/(m+1)$ of Ferrero, Gazzola, & Weth, *Analysis* 2005, Theorem 1.3), we establish modewise stability for $\kappa \le j_{m,1}$, ideal-induction stability at $\eta = 0$, and -- within the variational tearing lineage of Barston (1969, 1970, 1972), Tasso (1975), and Sun & Hu (DOI `10.5281/zenodo.25663108`, Dec 26, 2026) -- a symmetrized constant-resistivity disk pencil $T(\lambda)$ with 9/9 exact dyadic Arb-certified trial pairs establishing $\lambda^* > 0$ for all $\nu, \eta > 0$ with $\nu\eta \le 4 \times 10^{-5}$ ($\kappa = 7, m = 2$, both walls) plus four pointwise growth lower bounds (noting that paywalled full texts of Barston 1969/1970/1972, Tasso 1975, and Gibson & Whiteman 1968 were not inspected in full).

![Howard-Gupta Stabilization Curve and Certified CAP Summary](figures/fig1_howard_gupta_and_cap_summary.png)

![Purely Magnetic Resistive Tearing Region and Finite-Dissipation Disk Eigenmodes](figures/fig2_resistive_tearing_and_disk_cap.png)

---

## Repository Layout

- `paper/MANUSCRIPT.md` -- Complete reframed manuscript with verified outward-rounded tables and full bibliography (including Freidberg, *Ideal Magnetohydrodynamics*, Plenum 1987 / Cambridge 2014).
- `paper/COMPLETE_PROOFS.md` -- Complete self-contained proofs of Theorems 1, 2, 3a, and Lemmas 1-2.
- `paper/DISK_CAP_PROOFS.md` -- Complete proof and methodology for Theorem 3b (finite-dissipation disk CAP).
- `verifiers/` -- Standalone `python-flint` verifiers (`plane_mhd_verifier.py`, `plane_profile_gate.py`, `disk_mhd_verifier.py`, `tearing_variational_cert.py`, `disk_radial_check.py`, `disk_exact_residuals.py`, `disk_tail_audit.py`) and master suite `verify_all.py`.
- `certs/` -- All 14 whole-plane certificates (`certs/plane/`), 4 finite-dissipation disk certificates (`certs/disk/`), 9 exact dyadic tearing trial pairs (`certs/tearing/tearing_certs.json`), and verified summary/reference data (`certs/reference_data/`).
- `lean/` -- Standalone Lean 4.37.1 formalization (`MHD2DCAP.lean`, `lakefile.lean`, `lean-toolchain`) proving 13 algebraic/combinatorial structural lemmas with zero warnings, zero `sorry`, and strictly `[propext]` or no axioms.
- `scripts/generate_figures.py` -- Reproducible script generating the two publication figures in `figures/`.
- `SHA256SUMS` -- SHA-256 integrity manifest covering all repository files.

---

## Reproduction

### 1. Python / `python-flint` End-to-End Verification
Requires Python 3.10+ with `python-flint` (tested with `python-flint 0.9.0`) and `mpmath` (for 60-dps physical radial checks):

```bash
python3 -B verifiers/verify_all.py
python3 -B verifiers/disk_tail_audit.py
python3 -B verifiers/disk_exact_residuals.py
```

### 2. Lean 4.37.1 Verification
Requires Lean `4.37.1` (see `lean/lean-toolchain`):

```bash
cd lean
lean MHD2DCAP.lean
lake build
```

### 3. Integrity Check
```bash
shasum -a 256 -c SHA256SUMS
```

---

## License

MIT License (see `LICENSE`).
