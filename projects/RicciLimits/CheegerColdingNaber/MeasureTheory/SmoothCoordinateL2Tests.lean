/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.ContinuousMap.SmoothCoordinateDensity
import CheegerColdingNaber.MeasureTheory.ContinuousL2Tests

/-! Smooth weights of injective coordinates determine canonical L2 coefficients. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace MeasureTheory

/-- Smooth full-coordinate tests determine an L2 element when the compact
coordinate realization is injective. No separating-coordinate claim is assumed
for a general harmonic map. -/
theorem Lp.eq_of_integral_mul_smooth_coordinates_eq
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] {k : ℕ}
    (F : C(Z, EuclideanSpace ℝ (Fin k))) (hF : Function.Injective F)
    (f g : Lp ℝ 2 μ)
    (h : ∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ ψ →
      (∫ z, f z * ψ (F z) ∂μ) = ∫ z, g z * ψ (F z) ∂μ) : f = g := by
  apply Lp.eq_of_integral_mul_continuous_eq μ
  intro T
  have hh : inner ℝ f (ContinuousMap.toLp 2 μ ℝ T) =
      inner ℝ g (ContinuousMap.toLp 2 μ ℝ T) := by
    refine (ContinuousMap.denseRange_smooth_coordinate_weights F hF).induction_on T ?_ ?_
    · exact isClosed_eq (continuous_const.inner (ContinuousMap.toLp 2 μ ℝ).continuous)
        (continuous_const.inner (ContinuousMap.toLp 2 μ ℝ).continuous)
    · intro ψ
      simpa only [inner_continuous_toLp_eq_integral, ContinuousMap.coe_mk,
        Function.comp_apply] using h ψ.1 ψ.2
  simpa only [inner_continuous_toLp_eq_integral] using hh

/-- Bounds on all smooth coordinate tests give the exact L2 norm bound on an
injective compact coordinate realization. -/
theorem Lp.norm_le_of_smooth_coordinate_inner_bound
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] {k : ℕ}
    (F : C(Z, EuclideanSpace ℝ (Fin k))) (hF : Function.Injective F)
    (f : Lp ℝ 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (ψ : EuclideanSpace ℝ (Fin k) → ℝ) (hψ : ContDiff ℝ ∞ ψ),
      |∫ z, f z * ψ (F z) ∂μ| ≤ C *
        ‖ContinuousMap.toLp 2 μ ℝ ⟨ψ ∘ F, hψ.continuous.comp F.continuous⟩‖) : ‖f‖ ≤ C := by
  apply Lp.norm_le_of_continuous_inner_bound μ f hC
  intro T
  have hh : |inner ℝ f (ContinuousMap.toLp 2 μ ℝ T)| ≤
      C * ‖ContinuousMap.toLp 2 μ ℝ T‖ := by
    refine (ContinuousMap.denseRange_smooth_coordinate_weights F hF).induction_on T ?_ ?_
    · exact isClosed_le
        (continuous_const.inner (ContinuousMap.toLp 2 μ ℝ).continuous).abs
        (continuous_const.mul (ContinuousMap.toLp 2 μ ℝ).continuous.norm)
    · intro ψ
      simpa only [inner_continuous_toLp_eq_integral, ContinuousMap.coe_mk,
        Function.comp_apply] using h ψ.1 ψ.2
  simpa only [inner_continuous_toLp_eq_integral] using hh
end MeasureTheory
