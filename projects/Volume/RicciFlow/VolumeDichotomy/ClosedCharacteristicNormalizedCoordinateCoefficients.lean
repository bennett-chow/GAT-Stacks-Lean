/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Universal local norm bounds for normalized product metric coefficients -/
noncomputable section
open Filter Set
open scoped Topology InnerProductSpace
namespace RicciFlow.VolumeDichotomy
variable {X V : Type*} [TopologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
/-- Normalizing the central product metric gives universal nearby bounds,
independently of the chart, center or size of its coefficients. This works
with the product max norm and does not assume an inner-product model. -/
theorem eventually_normalized_metric_coefficient_bounds
    (B : X → V →L[ℝ] V →L[ℝ] ℝ) (p : X) (hB : ContinuousAt B p)
    (center : ∀ v : V, ‖v‖^2 ≤ B p v v ∧ B p v v ≤ 2 * ‖v‖^2) :
    ∀ᶠ x in 𝓝 p, ∀ v : V,
      ‖v‖ / 2 ≤ Real.sqrt (B x v v) ∧ Real.sqrt (B x v v) ≤ 2 * ‖v‖ := by
  have hn : Tendsto (fun x => ‖B x - B p‖) (𝓝 p) (𝓝 (0 : ℝ)) := by
    have hc : ContinuousAt (fun x : X => ‖B x - B p‖) p :=
      (hB.sub continuousAt_const).norm
    change Tendsto (fun x => ‖B x - B p‖) (𝓝 p) (𝓝 ‖B p - B p‖) at hc
    simpa only [sub_self, norm_zero] using hc
  filter_upwards [(tendsto_order.mp hn).2 (1/2) (by norm_num)] with x hd v
  have he : |B x v v - B p v v| ≤ (1/2 : ℝ) * ‖v‖^2 := by
    calc
      _ = ‖((B x-B p) v) v‖ := by
        simp only [sub_apply, Real.norm_eq_abs]
      _ ≤ ‖(B x-B p) v‖ * ‖v‖ := ((B x-B p) v).le_opNorm v
      _ ≤ (‖B x-B p‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right ((B x-B p).le_opNorm v) (norm_nonneg _)
      _ ≤ ((1/2 : ℝ) * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd.le (norm_nonneg _))
          (norm_nonneg _)
      _ = _ := by ring
  have hlow : (1/2 : ℝ) * ‖v‖^2 ≤ B x v v := by
    linarith only [(center v).1,(abs_le.mp he).1]
  have hupp : B x v v ≤ (5/2 : ℝ) * ‖v‖^2 := by
    linarith only [(center v).2,(abs_le.mp he).2]
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith only [hlow,sq_nonneg ‖v‖]
  · apply (Real.sqrt_le_left (mul_nonneg (by norm_num) (norm_nonneg v))).mpr
    nlinarith only [hupp,sq_nonneg ‖v‖]

/-- The product max norm is uniformly comparable with the unit-time product
quadratic form; no inner-product structure on the product model is used. -/
theorem time_product_quadratic_center_bounds
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (v : ℝ × F) :
    ‖v‖^2 ≤ v.1^2 + ⟪v.2,v.2⟫_ℝ ∧ v.1^2 + ⟪v.2,v.2⟫_ℝ ≤ 2 * ‖v‖^2 := by
  rw [Prod.norm_def,real_inner_self_eq_norm_sq,Real.norm_eq_abs]
  rcases le_total |v.1| ‖v.2‖ with h | h
  · rw [max_eq_right h]
    have square : v.1^2 ≤ ‖v.2‖^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg v.1) h 2
    constructor <;> nlinarith only [square,sq_nonneg v.1]
  · rw [max_eq_left h, sq_abs]
    have square : ‖v.2‖^2 ≤ v.1^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (norm_nonneg v.2) h 2
    constructor <;> nlinarith only [square,sq_nonneg ‖v.2‖]

end RicciFlow.VolumeDichotomy
