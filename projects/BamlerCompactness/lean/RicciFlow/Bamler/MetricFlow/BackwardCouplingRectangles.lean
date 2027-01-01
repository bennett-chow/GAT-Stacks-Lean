/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.BackwardCoupling
import Mathlib.MeasureTheory.Integral.Average
/-! # Rectangle evaluation and point selection for backward couplings -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The canonical backward coupling of a rectangle is the restricted kernel average. -/
theorem ConjugateHeatFlow.backwardCoupling_apply_prod
    (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t)
    {A : Set (F.Slice s)} {B : Set (F.Slice t)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.backwardCoupling F s t hst (A ×ˢ B) =
      ∫⁻ y in B, F.kernel s t hst y A ∂(μ.probability t : Measure (F.Slice t)) := by
  rw [backwardCoupling, Measure.map_apply measurable_swap (hA.prod hB)]
  have heq : Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A := by ext p; simp [and_comm]
  rw [heq, Measure.compProd_apply_prod hB hA]

/-- Positive canonical rectangle mass selects an actual later point in the target event. -/
theorem ConjugateHeatFlow.exists_mem_of_backwardCoupling_mass
    (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow)
    (s t : I) (hst : s ≤ t) {A : Set (F.Slice s)} {B : Set (F.Slice t)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {b : ℝ≥0∞} (hb : 0 < b)
    (hmass : b ≤ μ.backwardCoupling F s t hst (A ×ˢ B)) :
    ∃ y ∈ B, b ≤ F.kernel s t hst y A := by
  classical
  have heq : (∫⁻ y, B.indicator (fun y => F.kernel s t hst y A) y
      ∂(μ.probability t : Measure (F.Slice t))) =
      μ.backwardCoupling F s t hst (A ×ˢ B) := by
    rw [lintegral_indicator hB, μ.backwardCoupling_apply_prod F s t hst hA hB]
  obtain ⟨y, hy⟩ := exists_lintegral_le
    (μ := (μ.probability t : Measure (F.Slice t)))
    (f := B.indicator (fun y => F.kernel s t hst y A))
    (by rw [heq]; finiteness)
  rw [heq] at hy
  have hyB : y ∈ B := by
    by_contra h
    rw [indicator_of_notMem h] at hy
    exact (not_le_of_gt hb) (hmass.trans hy)
  exact ⟨y, hyB, by simpa only [indicator_of_mem hyB] using hmass.trans hy⟩
end Bamler.MetricFlow
