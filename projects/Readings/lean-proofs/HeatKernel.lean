/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # The Euclidean heat kernel

Fix `n : ℕ`, a centre `y` in `ℝⁿ = EuclideanSpace ℝ (Fin n)`, and a time `t > 0`.  The
Euclidean heat kernel centred at `y` is
`p(t, x) = (4πt)^{-n/2} exp(−‖x − y‖²/(4t))`.
The normalisation `(4πt)^{-n/2}` makes `p(t, ·)` a probability density, and the factor `4t`
in the exponent makes `p` solve `∂ₜ p = Δp` with the analyst's Laplacian `Δ = ∑ ∂ᵢ²`.

We prove, for `t > 0`:
* `heat_equation`: `∂ₜ p = Δₓ p`, with `Δ` Mathlib's Laplacian;
* `hasGradientAt_log`: `∇ log p = −(x − y)/(2t)`;
* `hessian_log`: `∇² log p = −(1/(2t)) Id`;
* `li_yau_equality`: `|∇ log p|² − ∂ₜ log p = n/(2t)`, the equality case of Li–Yau;
* `integral_eq_one`: `∫ p(t, x) dx = 1`.

The case `n = 0` is allowed (all statements hold trivially there).  All derivatives are computed
directly from the chain and product rules.

Source: Differential Geometry Stacks Project, `harmonic-functions/li-yau.html#gaussian`,
`gaussian.html`, `comparison-heat.html#gaussian` (ricciflow.org).
-/

namespace RicciFlow.Analysis.HeatKernel

open Real

/-- The Euclidean heat kernel centred at `y`:
`p(t, x) = (4πt)^{-n/2} exp(−‖x − y‖²/(4t))`.  It is meaningful for `t > 0`; for `t ≤ 0` the
formula is Lean junk and no theorem below uses it there. -/
noncomputable def heatKernel (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (4 * π * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * t))

section Helpers

variable {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} {t : ℝ}

/-- The normalising factor `(4πt)^{-n/2}` is positive for `t > 0` (the base `4πt` is positive). -/
lemma prefactor_pos (ht : 0 < t) : 0 < (4 * π * t) ^ (-(n : ℝ) / 2) :=
  Real.rpow_pos_of_pos (by positivity) _

/-- For `t > 0` the heat kernel is strictly positive, so its logarithm is a genuine logarithm. -/
lemma heatKernel_pos (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    0 < heatKernel n y t x :=
  mul_pos (prefactor_pos ht) (Real.exp_pos _)

/-- For `t > 0`, `log p(t, z) = log (4πt)^{-n/2} − ‖z − y‖²/(4t)`; positivity of `t` makes
both factors of `p` positive, so the logarithm of the product splits. -/
lemma log_heatKernel (ht : 0 < t) (z : EuclideanSpace ℝ (Fin n)) :
    Real.log (heatKernel n y t z) =
      Real.log ((4 * π * t) ^ (-(n : ℝ) / 2)) - ‖z - y‖ ^ 2 / (4 * t) := by
  unfold heatKernel
  rw [Real.log_mul (prefactor_pos ht).ne' (Real.exp_pos _).ne', Real.log_exp]; ring

/-- Spatial first derivative: `D_z p(t, ·) = −p(t, z)/(2t) · ⟪z − y, ·⟫`.  This holds for
every real `t`, with Lean's convention `0⁻¹ = 0` at `t = 0`. -/
lemma hasFDerivAt_heatKernel (z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (heatKernel n y t)
      ((-(2 * t)⁻¹ * heatKernel n y t z) • innerSL ℝ (z - y)) z := by
  have hs : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => w - y)
      (ContinuousLinearMap.id ℝ _) z := (hasFDerivAt_id z).sub_const y
  have h := HasFDerivAt.const_mul (HasFDerivAt.exp
    (HasFDerivAt.mul_const (HasFDerivAt.neg (HasFDerivAt.norm_sq hs)) (4 * t)⁻¹))
    ((4 * π * t) ^ (-(n : ℝ) / 2))
  convert h using 1
  · funext w; simp [heatKernel, div_eq_mul_inv]
  ext v
  simp [heatKernel, div_eq_mul_inv]
  ring

/-- Helper form of `hasGradientAt_log`: `∇ log p(t, ·)(x) = −(x − y)/(2t)` for `t > 0`. -/
lemma hasGradientAt_log_aux (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z => Real.log (heatKernel n y t z)) (-(2 * t)⁻¹ • (x - y)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hs : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => w - y)
      (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const y
  have h := HasFDerivAt.const_sub (HasFDerivAt.mul_const (HasFDerivAt.norm_sq hs) (4 * t)⁻¹)
    (Real.log ((4 * π * t) ^ (-(n : ℝ) / 2)))
  have he : (fun z => Real.log (heatKernel n y t z)) = fun z =>
      Real.log ((4 * π * t) ^ (-(n : ℝ) / 2)) - ‖z - y‖ ^ 2 * (4 * t)⁻¹ := by
    funext z; rw [log_heatKernel ht z]; ring
  rw [he]
  convert h using 1
  ext v
  simp
  field_simp
  ring

/-- Time derivative: `∂ₜ p(t, x) = p(t, x) (‖x − y‖²/(4t²) − n/(2t))` for `t > 0`.  The
first term comes from the exponent `−‖x − y‖²/(4t)`, the second from `(4πt)^{-n/2}`; `t > 0`
is used for the power rule and for differentiating `1/t`. -/
lemma hasDerivAt_time (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s => heatKernel n y s x)
      (heatKernel n y t x * (‖x - y‖ ^ 2 / (4 * t ^ 2) - n / (2 * t))) t := by
  have h1 : HasDerivAt (fun s => 4 * π * s) (4 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * π)
  have h2 := h1.rpow_const (p := -(n : ℝ) / 2) (Or.inl (by positivity))
  have h3 : HasDerivAt (fun s => -‖x - y‖ ^ 2 / (4 * s)) (‖x - y‖ ^ 2 / (4 * t ^ 2)) t := by
    have := ((hasDerivAt_id t).const_mul 4).inv (by positivity)
    have := this.const_mul (-‖x - y‖ ^ 2)
    convert this using 1
    · funext s; simp [div_eq_mul_inv]
    · simp; field_simp
  have h := h2.mul h3.exp
  unfold heatKernel
  convert h using 1
  rw [Real.rpow_sub_one (by positivity)]
  field_simp
  ring


/-- The spatial derivative of `p(t, ·)` as a function of the base point. -/
lemma fderiv_heatKernel :
    fderiv ℝ (heatKernel n y t) =
      fun z => (-(2 * t)⁻¹ * heatKernel n y t z) • innerSL ℝ (z - y) := by
  funext z; exact (hasFDerivAt_heatKernel z).fderiv

/-- Second directional derivative:
`D²p(t, x)(v, v) = p(t, x) (⟪x − y, v⟫²/(4t²) − ‖v‖²/(2t))`. -/
lemma second_deriv (x v : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ 2 (heatKernel n y t) x ![v, v] =
      heatKernel n y t x * ((2 * t)⁻¹ ^ 2 * inner ℝ (x - y) v ^ 2 - (2 * t)⁻¹ * ‖v‖ ^ 2) := by
  rw [iteratedFDeriv_two_apply, fderiv_heatKernel]
  have hs : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => w - y)
      (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const y
  have hc := HasFDerivAt.const_mul (hasFDerivAt_heatKernel (y := y) (t := t) x) (-(2 * t)⁻¹)
  have hF := HasFDerivAt.comp x (innerSL ℝ).hasFDerivAt hs
  have h : HasFDerivAt (fun z => (-(2 * t)⁻¹ * heatKernel n y t z) • innerSL ℝ (z - y)) _ x :=
    HasFDerivAt.smul hc hF
  rw [h.fderiv]
  have hv : (innerSL ℝ v) v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  rw [hv, innerSL_apply_apply]
  ring

/-- The Laplacian of the heat kernel in the space variable:
`Δp(t, x) = p(t, x) (‖x − y‖²/(4t²) − n/(2t))`.  It is the sum of the second directional
derivatives over the standard orthonormal basis; Parseval gives `∑ ⟪x − y, eᵢ⟫² = ‖x − y‖²`
and `∑ ‖eᵢ‖² = n`.  The hypothesis `t > 0` is not needed here but keeps the formula in the
range where it is used. -/
lemma laplacian_heatKernel (_ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (heatKernel n y t) x =
      heatKernel n y t x * (‖x - y‖ ^ 2 / (4 * t ^ 2) - n / (2 * t)) := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [second_deriv]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : ∑ i, inner ℝ (x - y) (b i) ^ 2 = ‖x - y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq]; congr 1; exact real_inner_comm _ _
  have h2 : ∑ i, ‖b i‖ ^ 2 = n := by
    simp [b.orthonormal.1]
  rw [h1, h2]
  field_simp
  ring

end Helpers

/-- **The heat equation.** For `t > 0` and every `x`, the time derivative of the Euclidean heat
kernel equals its spatial Laplacian (Mathlib's `Δ`, the trace of the second derivative):
`∂ₜ p(t, x) = Δₓ p(t, x)`.  Both sides equal `p(t, x) (‖x − y‖²/(4t²) − n/(2t))`; `t > 0` is
used only for the time derivative. -/
theorem heat_equation (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (x : EuclideanSpace ℝ (Fin n)) (ht : 0 < t) :
    HasDerivAt (fun s => heatKernel n y s x) (Laplacian.laplacian (heatKernel n y t) x) t := by
  rw [laplacian_heatKernel ht x]
  exact hasDerivAt_time ht x

/-- **Gradient of `log p`.** For `t > 0`, `∇ log p(t, ·)(x) = −(x − y)/(2t)`: the logarithm is a
constant minus `‖z − y‖²/(4t)`, whose gradient is `(x − y)/(2t)`. -/
theorem hasGradientAt_log (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (x : EuclideanSpace ℝ (Fin n)) (ht : 0 < t) :
    HasGradientAt (fun z => Real.log (heatKernel n y t z)) (-(2 * t)⁻¹ • (x - y)) x :=
  hasGradientAt_log_aux ht x

/-- **Hessian of `log p`.** For `t > 0`, the derivative of the gradient field of `log p(t, ·)` is
`−(1/(2t)) Id` at every point: the gradient is the affine field `z ↦ −(z − y)/(2t)`. -/
theorem hessian_log (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (x : EuclideanSpace ℝ (Fin n)) (ht : 0 < t) :
    HasFDerivAt (gradient (fun z => Real.log (heatKernel n y t z)))
      (-(2 * t)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x := by
  have hg : gradient (fun z => Real.log (heatKernel n y t z)) = fun z => -(2 * t)⁻¹ • (z - y) :=
    funext fun z => (hasGradientAt_log_aux ht z).gradient
  rw [hg]
  exact ((hasFDerivAt_id x).sub_const y).const_smul (-(2 * t)⁻¹ : ℝ)

/-- **Li–Yau equality.** For `t > 0`, `|∇ log p|² − ∂ₜ log p = n/(2t)` at every point; the
Euclidean heat kernel is the equality case of the Li–Yau gradient estimate.  Here
`|∇ log p|² = ‖x − y‖²/(4t²)` and `∂ₜ log p = ‖x − y‖²/(4t²) − n/(2t)`; `t > 0` makes `p`
positive, so `log p` is differentiable. -/
theorem li_yau_equality (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (x : EuclideanSpace ℝ (Fin n)) (ht : 0 < t) :
    ‖gradient (fun z => Real.log (heatKernel n y t z)) x‖ ^ 2
      - deriv (fun s => Real.log (heatKernel n y s x)) t = n / (2 * t) := by
  have hp := (heatKernel_pos (y := y) ht x).ne'
  rw [(hasGradientAt_log_aux ht x).gradient, ((hasDerivAt_time ht x).log hp).deriv,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- **Unit mass.** For `t > 0`, `∫ p(t, x) dx = 1` with respect to Lebesgue measure on
`EuclideanSpace ℝ (Fin n)`.  Translate by `y` and use `∫ exp(−b‖x‖²) dx = (π/b)^{n/2}` with
`b = 1/(4t) > 0`; the result `(4πt)^{n/2}` cancels the normalising factor. -/
theorem integral_eq_one (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    ∫ x, heatKernel n y t x = 1 := by
  have hb : 0 < (4 * t)⁻¹ := by positivity
  have hshift := MeasureTheory.integral_sub_right_eq_self (μ := MeasureTheory.volume)
    (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (-(4 * t)⁻¹ * ‖x‖ ^ 2)) y
  have hg := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := EuclideanSpace ℝ (Fin n)) hb
  have he : (fun x => heatKernel n y t x) = fun x =>
      (4 * π * t) ^ (-(n : ℝ) / 2) * Real.exp (-(4 * t)⁻¹ * ‖x - y‖ ^ 2) := by
    funext x; unfold heatKernel; congr 2; ring
  have : π / (4 * t)⁻¹ = 4 * π * t := by field_simp
  rw [he, MeasureTheory.integral_const_mul, hshift, hg, finrank_euclideanSpace_fin, this,
    ← Real.rpow_add (by positivity), show -(n : ℝ) / 2 + n / 2 = 0 by ring, Real.rpow_zero]

end RicciFlow.Analysis.HeatKernel
