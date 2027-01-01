/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.VaryingStrongWeakPairings

/-! Exact L2 norm convergence from original weak tests and a sharp norm upper bound. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace MeasureTheory

/-- Scalar weak tests and a sharp limiting upper bound force convergence of
the actual squared canonical L2 norms. -/
theorem tendsto_norm_sq_of_varying_weak_tests_and_sharp_norm
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μs : ∀ i, ProbabilityMeasure (X i)) (e : ∀ i, C(X i, Z))
    {ν : ProbabilityMeasure Z}
    (hμ : Tendsto (fun i => (μs i).map (e i)) atTop (𝓝 ν))
    (u : ∀ i, Lp ℝ 2 (μs i : Measure (X i))) (f : Lp ℝ 2 (ν : Measure Z))
    (hweak : ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, u i x * T (e i x)
      ∂(μs i : Measure (X i))) atTop (𝓝 (∫ z, f z * T z ∂(ν : Measure Z))))
    (hnorm : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ‖u i‖ ^ 2 ≤ ‖f‖ ^ 2 + ε)
    : Tendsto (fun i => ‖u i‖ ^ 2) atTop (𝓝 (‖f‖ ^ 2)) := by
  have hb : ∃ B : ℝ, ∀ᶠ i in atTop, ‖u i‖ ≤ B := by
    refine ⟨‖f‖ + 1, ?_⟩
    filter_upwards [hnorm 1 (by norm_num)] with i hi
    nlinarith [norm_nonneg (u i), norm_nonneg f]
  simpa only [real_inner_self_eq_norm_sq] using
    tendsto_inner_of_varying_strong_weak_tests μs e hμ u u f f hweak hnorm hweak hb
end MeasureTheory
