/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.NewIntermediateReproduction
import RicciFlow.Bamler.MetricFlow.Concentration
import RicciFlow.MeasureTheory.MetricVariance.Isometry
import RicciFlow.MeasureTheory.WassersteinOne.Isometry
/-! # Compatibility of actual incoming kernels represented in an endpoint flow -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
/-- Exact endpoint row maps through a measurable embedding reflect old-future
reproduction. No metric or Markov hypothesis on the lifted kernels is needed. -/
theorem kernel_comp_of_endpoint_row_maps
    {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ)
    (G : MetricFlow.{u} ({a} ∪ (I ∩ Ioi a)))
    {X : Type v} [MeasurableSpace X]
    (f : X → G.Slice ⟨a, Or.inl rfl⟩) (hf : MeasurableEmbedding f)
    (e : ∀ U : {t : I // a < (t : ℝ)},
      F.Slice U.1 ≃ᵢ G.Slice ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩)
    (he : ∀ U V (hUV : U.1 ≤ V.1) z,
      (F.kernel U.1 V.1 hUV z).map (e U) =
        G.kernel ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩
          ⟨V.1, Or.inr ⟨V.1.property, V.property⟩⟩ hUV (e V z))
    (β : ∀ U : {t : I // a < (t : ℝ)}, Kernel (F.Slice U.1) X)
    (hβ : ∀ U z, (β U z).map f = G.kernel ⟨a, Or.inl rfl⟩
      ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U z))
    (U V : {t : I // a < (t : ℝ)}) (hUV : U.1 ≤ V.1) :
    β U ∘ₖ F.kernel U.1 V.1 hUV = β V := by
  apply Kernel.ext
  intro z
  apply hf.map_injective
  ext A hA
  rw [Measure.map_apply hf.measurable hA,
    Kernel.comp_apply' _ _ _ (hf.measurable hA), hβ V z]
  simp_rw [← Measure.map_apply hf.measurable hA, hβ]
  have hh := congrArg (fun k => k (e V z) A)
    (G.kernel_comp ⟨a, Or.inl rfl⟩
      ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩
      ⟨V.1, Or.inr ⟨V.1.property, V.property⟩⟩ U.property.le hUV)
  rw [Kernel.comp_apply' _ _ _ hA, ← he U V hUV z,
    lintegral_map (Kernel.measurable_coe _ hA) (e U).continuous.measurable] at hh
  exact hh
end Bamler.MetricFlow
namespace Bamler.MetricFlow
/-- An isometric lift of endpoint rows preserves their full pairwise
concentration bound, with exactly the same H. -/
theorem endpoint_lift_concentration
    {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ)
    (G : MetricFlow.{u} ({a} ∪ (I ∩ Ioi a)))
    {X : Type v} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : X → G.Slice ⟨a, Or.inl rfl⟩) (hf : Isometry f)
    (e : ∀ U : {t : I // a < (t : ℝ)},
      F.Slice U.1 ≃ᵢ G.Slice ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩)
    (β : ∀ U : {t : I // a < (t : ℝ)}, Kernel (F.Slice U.1) X)
    [∀ U, IsMarkovKernel (β U)]
    (hβ : ∀ U z, (β U z).map f = G.kernel ⟨a, Or.inl rfl⟩
      ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U z))
    {H : ℝ≥0} (hG : G.IsHConcentrated H)
    (U : {t : I // a < (t : ℝ)}) (y z : F.Slice U.1) :
    metricVariance (β U y) (β U z) ≤
      edist y z ^ 2 + ENNReal.ofReal ((H : ℝ) * (U.1 - a)) := by
  have hh := hG ⟨a, Or.inl rfl⟩
    ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U y) (e U z)
  rw [← hβ U y, ← hβ U z, metricVariance_map_isometry _ _ hf,
    (e U).isometry.edist_eq] at hh
  exact hh
end Bamler.MetricFlow
namespace Bamler.MetricFlow
/-- Actual incoming endpoint lifts, old-kernel map equations and the outgoing
ambient Dirac comparison imply reproduction through the new intermediate time.
Incoming reproduction and variance bounds are derived from those map equations. -/
theorem kernel_comp_of_endpoint_lifts
    {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ)
    (G : MetricFlow.{u} ({a} ∪ (I ∩ Ioi a)))
    {H : ℝ≥0} (hG : G.IsHConcentrated H)
    {X : Type v} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (f : X → G.Slice ⟨a, Or.inl rfl⟩) (hf : Isometry f)
    (e : ∀ U : {t : I // a < (t : ℝ)},
      F.Slice U.1 ≃ᵢ G.Slice ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩)
    (he : ∀ U V (hUV : U.1 ≤ V.1) z,
      (F.kernel U.1 V.1 hUV z).map (e U) =
        G.kernel ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩
          ⟨V.1, Or.inr ⟨V.1.property, V.property⟩⟩ hUV (e V z))
    (β : ∀ U : {t : I // a < (t : ℝ)}, Kernel (F.Slice U.1) X)
    [∀ U, IsMarkovKernel (β U)]
    (hβ : ∀ U z, (β U z).map f = G.kernel ⟨a, Or.inl rfl⟩
      ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U z))
    (r : ℕ → I) (har : ∀ n, a < (r n : ℝ))
    (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 a))
    (S : I) (hSa : (S : ℝ) < a)
    (κ : Kernel X (F.Slice S)) [IsMarkovKernel κ]
    (hcross : ∀ (U : {t : I // a < (t : ℝ)}) (z : F.Slice U.1) (x : X),
      wassersteinOnePrimal (F.kernelProbability S U.1 (hSa.trans U.property).le z)
        (κ x).toProbabilityMeasure ≤
        wassersteinOnePrimal (G.kernelProbability ⟨a, Or.inl rfl⟩
          ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U z))
          (Measure.dirac (f x)).toProbabilityMeasure)
    (T : {t : I // a < (t : ℝ)}) :
    κ ∘ₖ β T = F.kernel S T.1 (hSa.trans T.property).le := by
  have hb (U : {t : I // a < (t : ℝ)}) (z : F.Slice U.1) :
      (β U z).toProbabilityMeasure.map f = G.kernelProbability ⟨a, Or.inl rfl⟩
        ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U z) := by
    apply ProbabilityMeasure.toMeasure_injective
    simpa only [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
      kernelProbability] using hβ U z
  have hd (x : X) : (Measure.dirac x).toProbabilityMeasure.map f =
      (Measure.dirac (f x)).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
    exact Measure.map_dirac' hf.continuous.measurable x
  apply F.kernel_comp_of_new_intermediate a S hSa r har hr β
    (F.kernel_comp_of_endpoint_row_maps a G f hf.isClosedEmbedding.measurableEmbedding
      e he β hβ) κ ?_ H ?_ T
  · intro U z x
    have hh := hcross U z x
    rw [← hb U z, ← hd x, wassersteinOnePrimal_map_eq _ _ hf] at hh
    exact hh
  · intro U z
    simpa using F.endpoint_lift_concentration a G f hf e β hβ hG U z z
end Bamler.MetricFlow
