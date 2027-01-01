/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Bounded continuous tests on varying coordinate sources

Weak convergence of the actual pushforward probability measures transfers
bounded continuous integrals to the original, possibly varying sources.
The coordinate maps and their measurability are explicit.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace MeasureTheory.ProbabilityMeasure
/-- Weak coordinate laws transfer bounded continuous tests to their actual sources. -/
theorem tendsto_integral_comp_of_tendsto_map
    {J : Type*} {l : Filter J} {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    {Z : (i : J) → Ω i → T} (hZ : ∀ i, Measurable (Z i))
    {ν : ProbabilityMeasure T}
    (hlaw : Tendsto (β := ProbabilityMeasure T)
      (fun i => (⟨(μ i).map (Z i), inferInstance⟩ : ProbabilityMeasure T))
      l (𝓝 ν)) (f : BoundedContinuousFunction T ℝ) :
    Tendsto (fun i => ∫ x, f (Z i x) ∂μ i) l (𝓝 (∫ y, f y ∂(ν : Measure T))) := by
  have ht := (tendsto_iff_forall_integral_tendsto.mp hlaw) f
  change Tendsto (fun i => ∫ y, f y ∂(μ i).map (Z i)) l
    (𝓝 (∫ y, f y ∂(ν : Measure T))) at ht
  have heq (i : J) := integral_map (hZ i).aemeasurable
    (f.continuous.measurable.aestronglyMeasurable (μ := (μ i).map (Z i)))
  simp_rw [heq] at ht
  exact ht
end MeasureTheory.ProbabilityMeasure
