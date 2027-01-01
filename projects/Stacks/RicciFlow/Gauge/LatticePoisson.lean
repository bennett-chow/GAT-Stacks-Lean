/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Gauge.LatticeTheta

/-! # Theta inversion for the standard lattice and for orthogonal sums

Let `θ_M(τ) = ∑_{x ∈ ℤⁿ} exp(πi τ · xᵀMx)` be the theta series of an integral quadratic form `M`
on `ℤⁿ`, for `Im τ > 0` (`RicciFlow.Gauge.LatticeTheta.theta`). For a positive definite unimodular
lattice, that is, a **symmetric** integral Gram matrix `M` with `det M = 1`, Poisson summation on
`ℤⁿ` gives the inversion formula `θ_M(−1/τ) = (−iτ)^{n/2} θ_M(τ)`. Symmetry matters, since
`θ_M` sees only the symmetric part of `M`: for `M` with rows `(1, 1)`, `(0, 1)`, `det M = 1` and
`xᵀMx = x² + xy + y²` is positive, but the symmetric Gram matrix has determinant `3/4`, and at
`τ = it` the claimed inversion would give `θ_M(i/t)/t → 1` as `t → ∞`, whereas the Gaussian
Riemann sum tends to `∫ e^{−πQ} = 2/√3`. Throughout, `(−iτ)^{n/2}` means `((−iτ)^{1/2})ⁿ`, where
`(−iτ)^{1/2}` is the principal square root. Since `Re(−iτ) = Im τ > 0`, the principal square root
is the one with positive real part, and it is holomorphic in `τ`.

This file proves the inversion formula in the cases reachable from one-variable Poisson summation:

* the standard lattice `ℤⁿ` with `M = I` (`theta_one_inversion`): here `θ_I = θⁿ` with
  `θ = jacobiTheta`, and the one-variable formula `θ(−1/τ) = (−iτ)^{1/2} θ(τ)` is Mathlib's
  `jacobiTheta_S_smul`;
* orthogonal sums (`theta_fromBlocks_inversion`): if `θ_M` and `θ_N` satisfy the inversion formula
  with exponents `m/2` and `k/2`, then so does `θ_{M ⊕ N} = θ_M θ_N` with exponent `(m + k)/2`.

**Scope.** The general unimodular case needs Poisson summation on `ℤⁿ` for the Gaussian
`exp(πiτ yᵀMy)`, which does not factor into one-variable sums when `M` is not diagonal. Mathlib (at
the pinned revision) has Poisson summation only on `ℤ`, so the general symmetric unimodular case,
the characteristic shift and the application to Elkies' theorem are not proved here.

Source: Differential Geometry Stacks Project, gauge theory, `gauge-theory/donaldson/elkies.html`
(anchors `#summation`, `#poisson` and `#gaussian`), the theta inversion formula used in Elkies'
characterization of the standard lattice.
-/

open Matrix Complex

namespace RicciFlow.Gauge.LatticePoisson

open RicciFlow.Gauge.LatticeTheta

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The map `τ ↦ −1/τ` preserves the upper half-plane: `Im(−τ⁻¹) = Im τ / |τ|² > 0`. -/
theorem im_neg_inv_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-τ⁻¹).im := by
  have h := UpperHalfPlane.im_inv_neg_coe_pos ⟨τ, hτ⟩
  rwa [UpperHalfPlane.coe_mk, inv_neg] at h

/-- **One-variable theta inversion**, Mathlib's `jacobiTheta_S_smul` written for a complex number
`τ` with `Im τ > 0`: `θ(−1/τ) = (−iτ)^{1/2} θ(τ)` with `θ = jacobiTheta` and the principal square
root. It comes from Poisson summation on `ℤ` applied to the Gaussian `exp(πiτ x²)`. -/
theorem jacobiTheta_neg_inv {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta (-τ⁻¹) = (-I * τ) ^ (1 / 2 : ℂ) * jacobiTheta τ := by
  have h := jacobiTheta_S_smul ⟨τ, hτ⟩
  rwa [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, UpperHalfPlane.coe_mk,
    inv_neg] at h

/-- **Theta inversion for the standard lattice `ℤⁿ`.** For the identity form
`xᵀx = x₁² + ⋯ + xₙ²` and `Im τ > 0`,
`θ_I(−1/τ) = ((−iτ)^{1/2})ⁿ θ_I(τ)`, with the principal square root.

Proof. Both `τ` and `−1/τ` lie in the upper half-plane (`im_neg_inv_pos`), so `θ_I = θⁿ` at both
points (`theta_one`). Raise the one-variable formula `θ(−1/τ) = (−iτ)^{1/2} θ(τ)`
(`jacobiTheta_neg_inv`) to the `n`th power. -/
theorem theta_one_inversion [DecidableEq ι] (τ : ℂ) (hτ : 0 < τ.im) :
    theta (1 : Matrix ι ι ℤ) (-τ⁻¹) =
      ((-I * τ) ^ (1 / 2 : ℂ)) ^ Fintype.card ι * theta (1 : Matrix ι ι ℤ) τ := by
  rw [theta_one _ (im_neg_inv_pos hτ), theta_one _ hτ, jacobiTheta_neg_inv hτ, mul_pow]

/-- **Theta inversion passes to orthogonal sums.** Let `M` on `ℤ^ι` and `N` on `ℤ^κ` be positive
definite integral forms (hypotheses `hM`, `hN`; they give absolute convergence, so
`θ_{M ⊕ N} = θ_M θ_N` by `theta_fromBlocks`). If `θ_M(−1/τ) = ((−iτ)^{1/2})^{|ι|} θ_M(τ)` and
`θ_N(−1/τ) = ((−iτ)^{1/2})^{|κ|} θ_N(τ)` on the upper half-plane (hypotheses `hMinv`, `hNinv`),
then the orthogonal sum with block matrix `(M 0; 0 N)` on `ℤ^(ι ⊕ κ)` satisfies
`θ_{M ⊕ N}(−1/τ) = ((−iτ)^{1/2})^{|ι| + |κ|} θ_{M ⊕ N}(τ)`.

Proof. Factor `θ_{M ⊕ N}` at `−1/τ` and at `τ`, both in the upper half-plane, apply the two
inversion formulas and collect the powers of `(−iτ)^{1/2}`. -/
theorem theta_fromBlocks_inversion (M : Matrix ι ι ℤ) (N : Matrix κ κ ℤ)
    (hM : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) (hN : ∀ y : κ → ℤ, y ≠ 0 → 0 < y ⬝ᵥ N *ᵥ y)
    (hMinv : ∀ τ : ℂ, 0 < τ.im →
      theta M (-τ⁻¹) = ((-I * τ) ^ (1 / 2 : ℂ)) ^ Fintype.card ι * theta M τ)
    (hNinv : ∀ τ : ℂ, 0 < τ.im →
      theta N (-τ⁻¹) = ((-I * τ) ^ (1 / 2 : ℂ)) ^ Fintype.card κ * theta N τ)
    (τ : ℂ) (hτ : 0 < τ.im) :
    theta (fromBlocks M 0 0 N) (-τ⁻¹) =
      ((-I * τ) ^ (1 / 2 : ℂ)) ^ Fintype.card (ι ⊕ κ) * theta (fromBlocks M 0 0 N) τ := by
  rw [theta_fromBlocks M N hM hN _ (im_neg_inv_pos hτ), theta_fromBlocks M N hM hN _ hτ,
    hMinv τ hτ, hNinv τ hτ, Fintype.card_sum, pow_add]
  ring

end RicciFlow.Gauge.LatticePoisson
