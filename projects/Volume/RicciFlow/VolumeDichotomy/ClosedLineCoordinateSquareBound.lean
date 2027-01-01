/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.SliceMassComparison
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! # A local bound for signed splitting coordinates from their second moment

On a comparison cylinder the splitting coordinate has both signs.
A local gradient bound for the coordinate gives the required gradient
bound for its square, with twice the constant. The squared field has the
positive mass needed for the depth-weighted estimate.
-/
noncomputable section
open Set Metric MeasureTheory RicciFlow.Analysis.Parabolic.LocalCylinder
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]

/-- A local Bernstein estimate and an actual weighted second moment bound
control a signed coordinate on every smaller cylinder of positive depth. -/
theorem closedLine_coordinate_abs_bound_from_second_moment
    (μ : Measure E) [μ.IsAddHaarMeasure] (hn : 0 < Module.finrank ℝ E)
    {R a b C m₀ M₀ : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hab : a < b)
    (hC : 1 ≤ C) (hm₀ : 0 < m₀) (hM₀ : 0 ≤ M₀)
    (x₀ : E) (u ρ : ℝ → E → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ closedBall x₀ R))
    (hud : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, DifferentiableAt ℝ (u t) x)
    (hρ : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, m₀ ≤ ρ t x)
    (hmass : ∀ t ∈ Icc a b,
      ∫⁻ x in ball x₀ R, ENNReal.ofReal (u t x ^ 2 * ρ t x) ∂μ ≤ ENNReal.ofReal M₀)
    (hgrad : ∀ (x : E) (t r M : ℝ), 0 < r → r ≤ 1 → a ≤ t - r ^ 2 → t ≤ b →
      closedBall x r ⊆ ball x₀ R → 0 ≤ M →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ closedBall x r, |u s y| ≤ M) →
      ∀ y ∈ closedBall x (r / 2), r * ‖fderiv ℝ (u t) y‖ ≤ C * M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ t ∈ Icc a b, ∀ x ∈ closedBall x₀ R, δ ≤ parabolicDepth x₀ R a t x →
      |u t x| ≤ Real.sqrt (sliceMassCoefficient μ (2 * C) m₀ * M₀ * δ⁻¹ ^ Module.finrank ℝ E) := by
  let S (t : ℝ) (x : E) := u t x ^ 2
  have hsq := depth_weighted_bound_of_local_gradient μ hn hR hR1 hab (C₁ := 2 * C)
    (by linarith only [hC]) hm₀ hM₀ x₀ S ρ (hu.pow 2) (fun t _ x _ => sq_nonneg _)
    (fun t ht x hx => (hud t ht x hx).pow 2) hρ hmass
  have hfield : ∀ t ∈ Icc a b, ∀ x ∈ closedBall x₀ R,
      parabolicDepth x₀ R a t x ^ Module.finrank ℝ E * S t x ≤
        sliceMassCoefficient μ (2 * C) m₀ * M₀ := by
    apply hsq
    intro x t r B hr hr1 ha hb hball hB hbound y hy
    have hsub : closedBall x (r / 2) ⊆ closedBall x r := closedBall_subset_closedBall (by linarith)
    have ht : t ∈ Icc (t - r ^ 2) t := ⟨sub_le_self _ (sq_nonneg _), le_rfl⟩
    have habs (s : ℝ) (hs : s ∈ Icc (t - r ^ 2) t) (z : E) (hz : z ∈ closedBall x r) :
        |u s z| ≤ Real.sqrt B := by
      have H := hbound s hs z hz
      rw [abs_of_nonneg (show 0 ≤ S s z from sq_nonneg _)] at H
      apply Real.le_sqrt_of_sq_le
      simpa only [sq_abs] using H
    have hg := hgrad x t r (Real.sqrt B) hr hr1 ha hb hball (Real.sqrt_nonneg B) habs y hy
    have hd := hud t ⟨ha.trans ht.1, hb⟩ y (hball (hsub hy))
    change r * ‖fderiv ℝ ((u t) ^ 2) y‖ ≤ 2 * C * B
    calc
      _ = 2 * (|u t y| * (r * ‖fderiv ℝ (u t) y‖)) := by
        rw [fderiv_pow 2 hd, norm_smul, Real.norm_eq_abs]
        norm_num only [show 2 - 1 = (1 : ℕ) from rfl, pow_one, two_nsmul, ← two_mul,
          abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
        ring
      _ ≤ 2 * (Real.sqrt B * (C * Real.sqrt B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (habs t ht y (hsub hy)) hg
          (mul_nonneg hr.le (norm_nonneg _)) (Real.sqrt_nonneg B)) (by norm_num)
      _ = _ := by nlinarith only [Real.sq_sqrt hB, congrArg (fun z : ℝ => C * z) (Real.sq_sqrt hB)]
  intro t ht x hx hdepth
  apply Real.le_sqrt_of_sq_le
  simpa only [sq_abs] using
    bound_on_positive_depth_region hδ hdepth (sq_nonneg _) (hfield t ht x hx)

end RicciFlow.VolumeDichotomy
