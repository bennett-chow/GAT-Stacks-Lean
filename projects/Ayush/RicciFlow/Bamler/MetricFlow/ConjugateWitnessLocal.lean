/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateWitness
/-! # Local finite-variance conjugate witnesses without full support
The witness is produced from actual nonempty nearby slices.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Local nonempty slices supply a finite-variance conjugate flow on a time
neighborhood, without any support assumption. -/
theorem exists_local_finiteVariance_conjugateHeatFlow_of_local_nonempty
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    {δ : ℝ} (hδ : 0 < δ)
    (hne : ∀ t : I, (t : ℝ) ∈ Ioo ((t₀ : ℝ) - δ) ((t₀ : ℝ) + δ) →
      Nonempty (F.Slice t)) :
    ∃ (J : Set ℝ) (hJI : J ⊆ I) (_h₀ : (t₀ : ℝ) ∈ J),
      (∃ ε : ℝ, 0 < ε ∧ I ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ J) ∧
      ∃ μ : (F.restrict hJI).ConjugateHeatFlow,
        (∀ t, metricVariance
          (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t) ≠ ∞) := by
  let N := I ∩ Ioo ((t₀ : ℝ) - δ) ((t₀ : ℝ) + δ)
  have hNI : N ⊆ I := inter_subset_left
  have hN₀ : (t₀ : ℝ) ∈ N := ⟨t₀.property, by constructor <;> linarith⟩
  let T₀ : N := ⟨t₀, hN₀⟩
  by_cases hfut : ∃ T : N, T₀ < T
  · obtain ⟨T, hT⟩ := hfut
    let T' : I := ⟨T, T.property.1⟩
    obtain ⟨x⟩ := hne T' T.property.2
    refine ⟨I ∩ Iic (T' : ℝ), inter_subset_left,
      ⟨t₀.property, hT.le⟩, ?_, F.conjugateHeatKernel T' x,
      F.conjugateHeatKernel_variance_ne_top hF T' x⟩
    refine ⟨(T' : ℝ) - t₀, sub_pos.mpr hT, ?_⟩
    intro t ht
    exact ⟨ht.1, by change t ≤ (T' : ℝ); have := ht.2.2; linarith⟩
  · have ht : ∀ t : N, t ≤ T₀ := fun t => le_of_not_gt (fun h => hfut ⟨t, h⟩)
    have : Nonempty ((F.restrict hNI).Slice T₀) := hne t₀ hN₀.2
    obtain ⟨μ, hμfin, _⟩ :=
      (F.restrict hNI).exists_fullSupport_finiteVariance_conjugateHeatFlow_of_greatest
        (hF.restrict F hNI) T₀ ht
    exact ⟨N, hNI, hN₀, ⟨δ, hδ, subset_refl N⟩, μ, hμfin⟩
end Bamler.MetricFlow
