/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.PoissonCoordinates
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! Pointwise approximation and gradient control for actual Poisson differences.
These are the elementary transfer steps in Proposition 6.4(b,c), before Gram
normalization. They do not supply the Poisson inputs or vertex separation. -/

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Riemannian

/-- Errors in two scalar inputs transfer with the exact separation denominator. -/
theorem poissonDifferenceCoordinate_error_le {X : Type*} {h₀ h₁ f₀ f₁ : X → ℝ}
    {d : ℝ} (hd : 0 < d) (y : X) {e₀ e₁ : ℝ}
    (he₀ : |h₀ y - f₀ y| ≤ e₀) (he₁ : |h₁ y - f₁ y| ≤ e₁) :
    |poissonDifferenceCoordinate h₀ h₁ d y - poissonDifferenceCoordinate f₀ f₁ d y| ≤
      (e₁ + e₀) / (2 * d) := by
  have he : poissonDifferenceCoordinate h₀ h₁ d y -
      poissonDifferenceCoordinate f₀ f₁ d y =
        ((h₁ y - f₁ y) - (h₀ y - f₀ y)) / (2 * d) := by
    unfold poissonDifferenceCoordinate
    ring
  rw [he, abs_div, abs_of_pos (by positivity : 0 < 2 * d)]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add he₁ he₀)) (by positivity)

/-- Squared-distance approximation errors become first-order coordinate errors
under the explicit scale-relative separation bound. -/
theorem poissonDifferenceCoordinate_error_le_of_separated {X : Type*}
    {h₀ h₁ f₀ f₁ : X → ℝ} {d r α ε : ℝ} (hr : 0 < r) (hα : 0 < α) (hε : 0 ≤ ε)
    (hsep : α * r ≤ d) (y : X)
    (he₀ : |h₀ y - f₀ y| ≤ ε * r ^ 2) (he₁ : |h₁ y - f₁ y| ≤ ε * r ^ 2) :
    |poissonDifferenceCoordinate h₀ h₁ d y - poissonDifferenceCoordinate f₀ f₁ d y| ≤
      ε * r / α := by
  have hd := (mul_pos hα hr).trans_le hsep
  apply (poissonDifferenceCoordinate_error_le hd y he₀ he₁).trans
  apply (div_le_div_iff₀ (by positivity) hα).mpr
  have hh := mul_le_mul_of_nonneg_left hsep (by positivity : 0 ≤ 2 * ε * r)
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The coordinate gradient is controlled by the sum of the two actual
Poisson gradient norms, with no replacement by coordinatewise norms. -/
theorem poissonDifferenceCoordinate_gradient_le (g : SmoothRiemannianMetric I M)
    {h₀ h₁ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (h₀s : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h₀ U) (h₁s : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h₁ U)
    {d : ℝ} (hd : 0 < d) {y : M} (hy : y ∈ U) :
    Real.sqrt (normGradSqFun g (poissonDifferenceCoordinate h₀ h₁ d) y) ≤
      (Real.sqrt (normGradSqFun g h₁ y) + Real.sqrt (normGradSqFun g h₀ y)) / (2 * d) := by
  unfold normGradSqFun
  rw [grad_poissonDifferenceCoordinate g hU h₀s h₁s d hy, sqrt_inner_smul,
    abs_of_pos (by positivity : 0 < (2 * d)⁻¹)]
  have ht := sqrt_inner_add_le g y (gradFun g h₁ y) (-gradFun g h₀ y)
  simp only [← sub_eq_add_neg, map_neg, neg_apply, neg_neg] at ht
  simpa only [div_eq_mul_inv, mul_comm] using
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2 * d)⁻¹)

end CheegerJiangNaber
