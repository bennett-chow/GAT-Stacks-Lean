/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ExtendedIntermediateReproduction
import RicciFlow.Bamler.MetricFlow.EndpointLiftCompatibility
/-! # Incoming endpoint lifts compose with kernels into an extended past -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
/-- Actual endpoint row maps imply the incoming reproduction and concentration
needed for mixed composition into every earlier extended slice. The cross bound
is stated in the realized endpoint; its embedding need not be onto. -/
theorem kernel_comp_of_endpoint_lifts_in_extension
    {I J : Set ℝ} (F : MetricFlow.{u} I) (P : MetricFlow.{u} J)
    (hIJ : I ⊆ J) (j : FlowIsometricEmbedding F P hIJ) (a : ℝ)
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
    (S : J) (hSa : (S : ℝ) < a)
    (κ : Kernel X (P.Slice S)) [IsMarkovKernel κ]
    (hcross : ∀ (U : {t : I // a < (t : ℝ)}) (z : F.Slice U.1) (x : X),
      wassersteinOnePrimal (P.kernelProbability S ⟨U.1, hIJ U.1.property⟩
          (hSa.trans U.property).le (j.slice U.1 z))
        (κ x).toProbabilityMeasure ≤
        wassersteinOnePrimal (G.kernelProbability ⟨a, Or.inl rfl⟩
          ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U z))
          (Measure.dirac (f x)).toProbabilityMeasure)
    (T : {t : I // a < (t : ℝ)}) :
    κ ∘ₖ β T = (P.kernel S ⟨T.1, hIJ T.1.property⟩ (hSa.trans T.property).le).comap
      (j.slice T.1) (j.slice T.1).continuous.measurable := by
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
  apply F.kernel_comp_of_new_intermediate_in_extension P hIJ j a S hSa r har hr β
    (F.kernel_comp_of_endpoint_row_maps a G f hf.isClosedEmbedding.measurableEmbedding
      e he β hβ) κ ?_ H ?_ T
  · intro U z x
    have hh := hcross U z x
    rw [← hb U z, ← hd x, wassersteinOnePrimal_map_eq _ _ hf] at hh
    exact hh
  · intro U z
    simpa using F.endpoint_lift_concentration a G f hf e β hβ hG U z z
end Bamler.MetricFlow
