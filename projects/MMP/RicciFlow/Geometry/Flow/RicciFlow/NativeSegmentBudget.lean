/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFiniteStep
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Recovery on one fitted lift per endpoint pair -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- The chosen lift may depend on the endpoints. Only its interior
almost-everywhere budget is required, with no common null set. -/
def nativeSegmentBudgetContract : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] (p : X → Y) (Λ : ℝ≥0),
    (∀ x y, dist (p x) (p y) ≤ dist x y) →
    (∀ x y : X, let l := dist (p x) (p y)
      ∃ γ : ℝ → X, LipschitzWith Λ γ ∧ γ 0 = x ∧ γ l = y ∧
        (0 < l → ∀ᵐ s ∂volume.restrict (Ioo 0 l), Metric.ScalarDifferenceBudget γ s)) →
    Isometry p

/-- Integrate on the particular lifted curve carrying the estimates.
The scalar observable is the distance from its first point. -/
theorem native_segment_budget : nativeSegmentBudgetContract := by
  intro X Y _ _ p Λ hdist hseg
  rw [isometry_iff_dist_eq]
  intro x y
  refine le_antisymm (hdist x y) ?_
  let l := dist (p x) (p y)
  obtain ⟨γ, hγ, hx, hy, hbudget⟩ := hseg x y
  rcases (dist_nonneg (x := p x) (y := p y)).eq_or_lt with h | hl
  · rw [← h] at hy
    rw [← hx, ← hy, dist_self]
    exact dist_nonneg
  let r := fun t => dist (γ 0) (γ t)
  have hr : LipschitzWith Λ r := by
    simpa only [one_mul, Function.comp_def] using (LipschitzWith.dist_right (γ 0)).comp hγ
  have hder : ∀ᵐ t ∂volume.restrict (Icc 0 l), deriv r t ≤ 1 := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [hbudget hl, ae_restrict_of_ae hr.ae_differentiableAt_real] with t hb hd
    apply le_of_forall_pos_le_add
    intro η hη
    obtain ⟨u, hu, hu', hs⟩ := Metric.selected_steps_of_difference_budget γ t hb η hη
    have hu₀ : Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hu, hu'⟩
    have hlim : Tendsto (fun i => (r (t + u i) - r t) / u i) atTop (𝓝 (deriv r t)) := by
      simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm, Function.comp_def] using
        hd.hasDerivAt.tendsto_slope_zero_right.comp hu₀
    apply le_of_tendsto hlim
    filter_upwards [hu', hs] with i hi hi'
    refine le_trans (div_le_div_of_nonneg_right ?_ hi.le) hi'
    exact sub_le_iff_le_add'.mpr (dist_triangle _ _ _)
  have hac := hr.lipschitzOnWith.absolutelyContinuousOnInterval (a := 0) (b := l)
  have hi := intervalIntegral.integral_mono_ae_restrict hl.le
    hac.intervalIntegrable_deriv (intervalIntegrable_const (c := (1 : ℝ))) hder
  rw [hac.integral_deriv_eq_sub] at hi
  simpa only [r, l, hx, hy, dist_self, sub_zero, intervalIntegral.integral_const, smul_eq_mul,
    mul_one] using hi

end DifferentialGeometry.PDE.RicciFlow
end
