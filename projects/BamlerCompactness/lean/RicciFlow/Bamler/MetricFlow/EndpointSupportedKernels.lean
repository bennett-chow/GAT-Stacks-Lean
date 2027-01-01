/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Support
import RicciFlow.MeasureTheory.Measure.ProbabilitySupport
import Mathlib.Probability.Kernel.Composition.MapComap
/-! # Incoming endpoint kernels with values in intrinsic support -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- Construct actual measurable incoming kernels on the endpoint's intrinsic support.
Their inclusion maps are exact, their rows are Markov and have full support.
This restricts only the new target; it preserves every old ambient source point. -/
theorem exists_endpoint_support_lifts
    {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ)
    (G : MetricFlow.{u} ({a} ∪ (I ∩ Ioi a)))
    (e : ∀ U : {t : I // a < (t : ℝ)},
      F.Slice U.1 ≃ᵢ G.Slice ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩) :
    ∃ β : ∀ U : {t : I // a < (t : ℝ)},
        Kernel (F.Slice U.1) (G.sliceSupport ⟨a, Or.inl rfl⟩),
      (∀ U, IsMarkovKernel (β U)) ∧
        (∀ U z, (β U z).map Subtype.val = G.kernel ⟨a, Or.inl rfl⟩
          ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U z)) ∧
        ∀ U z, (β U z).IsOpenPosMeasure := by
  let A := G.sliceSupport ⟨a, Or.inl rfl⟩
  have hA : MeasurableSet A := (G.isClosed_sliceSupport _).measurableSet
  let κ (U : {t : I // a < (t : ℝ)}) :=
    (G.kernel ⟨a, Or.inl rfl⟩
      ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le).comap
        (e U) (e U).continuous.measurable
  have hfull (U : {t : I // a < (t : ℝ)}) (z : F.Slice U.1) :
      ∀ᵐ x ∂κ U z, x ∈ A := by
    rw [ae_iff]
    exact G.kernel_sliceSupport_compl _ _ U.property (e U z)
  let β (U : {t : I // a < (t : ℝ)}) :=
    (κ U).comapRight (MeasurableEmbedding.subtype_coe hA)
  have hβ (U : {t : I // a < (t : ℝ)}) : IsMarkovKernel (β U) := by
    apply Kernel.IsMarkovKernel.comapRight
    intro z
    rw [Subtype.range_coe]
    exact (prob_compl_eq_zero_iff hA).mp
      (G.kernel_sliceSupport_compl _ _ U.property (e U z))
  refine ⟨β, hβ, ?_, ?_⟩
  · intro U z
    change ((κ U z).comap Subtype.val).map (Subtype.val : A → _) = _
    rw [map_comap_subtype_coe hA, Measure.restrict_eq_self_of_ae_mem (hfull U z)]
    rfl
  · intro U z
    let μ := G.kernelProbability ⟨a, Or.inl rfl⟩
      ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U z)
    have hs : A = (μ : Measure (G.Slice ⟨a, Or.inl rfl⟩)).support :=
      G.sliceSupport_eq_kernel_support _ _ U.property (e U z)
    change ((μ : Measure _).comap (Subtype.val : A → _)).IsOpenPosMeasure
    rw [hs]
    exact μ.onSupport_isOpenPosMeasure
end Bamler.MetricFlow
