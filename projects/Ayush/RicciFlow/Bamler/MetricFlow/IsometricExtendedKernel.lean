/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.IsometricPastKernel
import RicciFlow.Bamler.MetricFlow.ExtendedEndpointCompatibility
import RicciFlow.Probability.Kernel.CompositionReflection
/-! # Compatible kernels into a prescribed isometric extended slice -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v w
namespace Bamler.MetricFlow
/-- Construct a kernel into a prescribed isometric earlier slice, retaining
its exact map, contraction, every inherited concentration bound, Gaussian law,
all original incoming compositions and all endpoint cross bounds. Incoming
composition is derived from the actual endpoint lifts, not assumed. -/
theorem exists_kernel_to_isometric_extended_slice
    {I J : Set ℝ} (F : MetricFlow.{u} I) (P : MetricFlow.{u} J)
    (hIJ : I ⊆ J) (f : FlowIsometricEmbedding F P hIJ) (b : ℝ)
    (G : MetricFlow.{u} ({b} ∪ (I ∩ Ioi b)))
    {H : ℝ≥0} (hG : G.IsHConcentrated H)
    (e : ∀ U : {t : I // b < (t : ℝ)},
      F.Slice U.1 ≃ᵢ G.Slice ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩)
    (he : ∀ U V (hUV : U.1 ≤ V.1) z,
      (F.kernel U.1 V.1 hUV z).map (e U) =
        G.kernel ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩
          ⟨V.1, Or.inr ⟨V.1.property, V.property⟩⟩ hUV (e V z))
    (β : ∀ U : {t : I // b < (t : ℝ)},
      Kernel (F.Slice U.1) (G.sliceSupport ⟨b, Or.inl rfl⟩))
    [∀ U, IsMarkovKernel (β U)]
    (hβ : ∀ U z, (β U z).map Subtype.val = G.kernel ⟨b, Or.inl rfl⟩
      ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U z))
    (r : ℕ → I) (hbr : ∀ n, b < (r n : ℝ))
    (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 b))
    (L : PastKernelLimit P b (G.sliceSupport ⟨b, Or.inl rfl⟩))
    (S : {s : J // (s : ℝ) < b})
    (hL : ∀ (U : {t : I // b < (t : ℝ)}) (z : F.Slice U.1)
        (x : G.sliceSupport ⟨b, Or.inl rfl⟩),
      wassersteinOnePrimal (P.kernelProbability S.1 ⟨U.1, hIJ U.1.property⟩
          (S.property.trans U.property).le (f.slice U.1 z))
        (L.kernel S x).toProbabilityMeasure ≤
        wassersteinOnePrimal (G.kernelProbability ⟨b, Or.inl rfl⟩
          ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U z))
          (Measure.dirac x.1).toProbabilityMeasure)
    {Y : Type v} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (j : Y ≃ᵢ P.Slice S.1)
    (η : ∀ U : {t : I // b < (t : ℝ)}, Kernel (F.Slice U.1) Y)
    [∀ U, IsMarkovKernel (η U)]
    (hη : ∀ U z, (η U z).map j = P.kernel S.1 ⟨U.1, hIJ U.1.property⟩
      (S.property.trans U.property).le (f.slice U.1 z)) :
    ∃ κ : Kernel (G.sliceSupport ⟨b, Or.inl rfl⟩) Y, ∃ (_ : IsMarkovKernel κ),
      κ.map j = L.kernel S ∧
      (∀ x y, wassersteinOnePrimal (κ x).toProbabilityMeasure
        (κ y).toProbabilityMeasure ≤ edist x y) ∧
      (∀ (H' : ℝ≥0), P.IsHConcentrated H' → ∀ x y,
        metricVariance (κ x) (κ y) ≤
          edist x y ^ 2 + ENNReal.ofReal ((H' : ℝ) * (b - S.1))) ∧
      (∀ τ : ℝ≥0, 0 < τ → ∀ φ : Y → ℝ,
        LipschitzWith (NNReal.sqrt τ)⁻¹ φ →
        ∃ g : G.sliceSupport ⟨b, Or.inl rfl⟩ → ℝ,
          LipschitzWith (NNReal.sqrt (Real.toNNReal (b - S.1) + τ))⁻¹ g ∧
          ∀ x, (∫ z, gaussianProfile (φ z) ∂κ x) = gaussianProfile (g x)) ∧
      (∀ U, κ ∘ₖ β U = η U) ∧
      ∀ U (z : F.Slice U.1) x,
        wassersteinOnePrimal (η U z).toProbabilityMeasure (κ x).toProbabilityMeasure ≤
          wassersteinOnePrimal (G.kernelProbability ⟨b, Or.inl rfl⟩
            ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U z))
            (Measure.dirac x.1).toProbabilityMeasure := by
  let : CompleteSpace (G.sliceSupport ⟨b, Or.inl rfl⟩) :=
    (G.isClosed_sliceSupport _).completeSpace_coe
  let : SecondCountableTopology Y := j.toHomeomorph.secondCountableTopology
  obtain ⟨κ, hκ, hm, hk, hv, hg⟩ := L.exists_kernel_to_isometric_slice S j
  refine ⟨κ, hκ, hm, hk, hv, hg, ?_, ?_⟩
  · intro U
    let ρ := (P.kernel S.1 ⟨U.1, hIJ U.1.property⟩
      (S.property.trans U.property).le).comap
        (f.slice U.1) (f.slice U.1).continuous.measurable
    have hηmap : (η U).map j = ρ := by
      apply Kernel.ext
      intro z
      exact (Kernel.map_apply _ j.continuous.measurable z).trans (hη U z)
    apply Kernel.comp_eq_of_target_maps j j.toHomeomorph.measurableEmbedding
      κ (L.kernel S) (β U) (η U) hm
    exact (F.kernel_comp_of_endpoint_lifts_in_extension P hIJ f b G hG
      Subtype.val isometry_subtype_coe e he β hβ r hbr hr S.1 S.property
      (L.kernel S) hL U).trans hηmap.symm
  · intro U z x
    have hηp : (η U z).toProbabilityMeasure.map j =
        P.kernelProbability S.1 ⟨U.1, hIJ U.1.property⟩
          (S.property.trans U.property).le (f.slice U.1 z) := by
      apply ProbabilityMeasure.toMeasure_injective
      exact hη U z
    have hκp : (κ x).toProbabilityMeasure.map j =
        (L.kernel S x).toProbabilityMeasure := by
      apply ProbabilityMeasure.toMeasure_injective
      exact (Kernel.map_apply κ j.continuous.measurable x).symm.trans
        (congrArg (fun k => k x) hm)
    rw [← wassersteinOnePrimal_map_eq_of_measurableEmbedding
      (η U z).toProbabilityMeasure (κ x).toProbabilityMeasure
      j.isometry j.toHomeomorph.measurableEmbedding, hηp, hκp]
    exact hL U z x
end Bamler.MetricFlow
