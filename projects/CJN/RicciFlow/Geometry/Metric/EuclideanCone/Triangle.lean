/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Metric.ConeDistance
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-! The cosine-law distance of any metric cone satisfies the triangle inequality. -/

noncomputable section

namespace Metric

private def polarPoint (r θ : ℝ) : ℂ := ⟨r * Real.cos θ, r * Real.sin θ⟩

private theorem dist_polarPoint_sq (r s α β : ℝ) :
    dist (polarPoint r α) (polarPoint s β) ^ 2 =
      r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (α - β) := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Real.cos_sub]
  simp only [Complex.sub_re, Complex.sub_im, polarPoint]
  nlinarith only [congrArg (fun t : ℝ => r ^ 2 * t) (Real.sin_sq_add_cos_sq α),
    congrArg (fun t : ℝ => s ^ 2 * t) (Real.sin_sq_add_cos_sq β)]

private theorem dist_polarPoint_le_coneDistance {Y : Type*} [PseudoMetricSpace Y]
    {x y : ℝ × Y} (hx : 0 ≤ x.1) (hy : 0 ≤ y.1) {α β : ℝ}
    (hangle : |α - β| ≤ min Real.pi (dist x.2 y.2)) :
    dist (polarPoint x.1 α) (polarPoint y.1 β) ≤ coneDistance x y := by
  apply (sq_le_sq₀ dist_nonneg (coneDistance_nonneg x y)).mp
  rw [dist_polarPoint_sq, coneDistance_sq hx hy]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (min_le_left _ _) hangle
  rw [Real.cos_abs] at hc
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hc (by positivity)) _

/-- Form the planar triangle by reducing the first two angular separations
until their sum is the endpoint angle. Its side lengths bound the cone distances. -/
theorem coneDistance_triangle {Y : Type*} [PseudoMetricSpace Y] {x y z : ℝ × Y}
    (hx : 0 ≤ x.1) (hy : 0 ≤ y.1) (hz : 0 ≤ z.1) :
    coneDistance x z ≤ coneDistance x y + coneDistance y z := by
  let α := min Real.pi (dist x.2 y.2)
  let β := min Real.pi (dist y.2 z.2)
  let γ := min Real.pi (dist x.2 z.2)
  have hα : 0 ≤ α := le_min Real.pi_pos.le dist_nonneg
  have hβ : 0 ≤ β := le_min Real.pi_pos.le dist_nonneg
  have hγ : 0 ≤ γ := le_min Real.pi_pos.le dist_nonneg
  have htri : γ ≤ α + β := by
    by_cases ha : Real.pi ≤ dist x.2 y.2
    · rw [show α = Real.pi from min_eq_left ha]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right hβ)
    by_cases hb : Real.pi ≤ dist y.2 z.2
    · rw [show β = Real.pi from min_eq_left hb]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left hα)
    rw [show α = _ from min_eq_right (le_of_not_ge ha),
      show β = _ from min_eq_right (le_of_not_ge hb)]
    exact (min_le_right _ _).trans (dist_triangle _ _ _)
  let a := min α γ
  have ha : 0 ≤ a := le_min hα hγ
  have hag : a ≤ γ := min_le_right _ _
  have hrest : γ - a ≤ β := by
    dsimp only [a]
    rcases le_total α γ with h | h
    · rw [min_eq_left h]; linarith
    · simpa only [min_eq_right h, sub_self] using hβ
  have he : coneDistance x z = dist (polarPoint x.1 0) (polarPoint z.1 γ) := by
    apply (sq_eq_sq₀ (coneDistance_nonneg x z) dist_nonneg).mp
    rw [dist_polarPoint_sq, coneDistance_sq hx hz, zero_sub, Real.cos_neg]
  rw [he]
  apply (dist_triangle _ (polarPoint y.1 a) _).trans
  apply add_le_add (dist_polarPoint_le_coneDistance hx hy _)
    (dist_polarPoint_le_coneDistance hy hz _)
  · rw [zero_sub, abs_neg, abs_of_nonneg ha]
    exact min_le_left _ _
  · rw [abs_of_nonpos (sub_nonpos.mpr hag), neg_sub]
    exact hrest

/-- The route through the vertex bounds every cone distance by the sum of the two radii. -/
theorem coneDistance_le_add_radius {Y : Type*} [PseudoMetricSpace Y] {x y : ℝ × Y}
    (hx : 0 ≤ x.1) (hy : 0 ≤ y.1) : coneDistance x y ≤ x.1 + y.1 := by
  apply (sq_le_sq₀ (coneDistance_nonneg x y) (add_nonneg hx hy)).mp
  rw [coneDistance_sq hx hy]
  have hc := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (min Real.pi (dist x.2 y.2)))
    (show 0 ≤ 2 * x.1 * y.1 by positivity)
  linarith only [hc]

end Metric
