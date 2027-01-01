/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.AdjoinIntermediate
import RicciFlow.Bamler.MetricFlow.EndpointLiftCompatibility
import RicciFlow.Bamler.MetricFlow.IsometricKernelGaussian
/-! # Full old-domain extension from actual ambient endpoint lifts -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow.PastKernelLimit
/-- Join the full old domain across one missing time, using actual incoming kernels
represented isometrically in an ambient endpoint flow. Incoming reproduction,
concentration and the Gaussian law are derived from its row maps. Simultaneous
outgoing approximations and the ambient cross bound supply the mixed identities.
Every old, incoming and outgoing kernel map is retained, with the original H. -/
theorem exists_adjoin_intermediate_of_endpoint_lifts
    {I : Set ℝ} {F : MetricFlow.{u} I} {a : ℝ}
    {X : Type u} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (K : PastKernelLimit F a X) {H : ℝ≥0} (hF : F.IsHConcentrated H) (haI : a ∉ I)
    (G : MetricFlow.{u} ({a} ∪ (I ∩ Ioi a))) (hG : G.IsHConcentrated H)
    (i : X → G.Slice ⟨a, Or.inl rfl⟩) (hi : Isometry i)
    (e : ∀ U : {t : I // a < (t : ℝ)},
      F.Slice U.1 ≃ᵢ G.Slice ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩)
    (he : ∀ U V (hUV : U.1 ≤ V.1) z,
      (F.kernel U.1 V.1 hUV z).map (e U) =
        G.kernel ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩
          ⟨V.1, Or.inr ⟨V.1.property, V.property⟩⟩ hUV (e V z))
    (β : ∀ U : {t : I // a < (t : ℝ)}, Kernel (F.Slice U.1) X)
    [∀ U, IsMarkovKernel (β U)]
    (hβ : ∀ U z, (β U z).map i = G.kernel ⟨a, Or.inl rfl⟩
      ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U z))
    (r : ℕ → I) (har : ∀ n, a < (r n : ℝ))
    (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 a))
    (hcross : ∀ (S : {s : I // (s : ℝ) < a}) (U : {t : I // a < (t : ℝ)})
        (z : F.Slice U.1) (x : X),
      wassersteinOnePrimal (F.kernelProbability S.1 U.1 (S.property.trans U.property).le z)
        (K.kernel S x).toProbabilityMeasure ≤
        wassersteinOnePrimal (G.kernelProbability ⟨a, Or.inl rfl⟩
          ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U z))
          (Measure.dirac (i x)).toProbabilityMeasure) :
    ∃ P : MetricFlow.{u} ({a} ∪ I), P.IsHConcentrated H ∧
      ∃ i₀ : X ≃ᵢ P.Slice ⟨a, Or.inl rfl⟩,
        ∃ e₀ : ∀ T : I, F.Slice T ≃ᵢ P.Slice ⟨T, Or.inr T.property⟩,
          (∀ S T (hST : S ≤ T) x,
            (F.kernel S T hST x).map (e₀ S) =
              P.kernel ⟨S, Or.inr S.property⟩ ⟨T, Or.inr T.property⟩ hST (e₀ T x)) ∧
          (∀ U x, (β U x).map i₀ =
            P.kernel ⟨a, Or.inl rfl⟩ ⟨U.1, Or.inr U.1.property⟩ U.property.le (e₀ U.1 x)) ∧
          (∀ S x, (K.kernel S x).map (e₀ S.1) =
            P.kernel ⟨S.1, Or.inr S.1.property⟩ ⟨a, Or.inl rfl⟩ S.property.le (i₀ x)) := by
  have hb (U : {t : I // a < (t : ℝ)}) (z : F.Slice U.1) :
      (β U z).toProbabilityMeasure.map i = G.kernelProbability ⟨a, Or.inl rfl⟩
        ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U z) := by
    apply ProbabilityMeasure.toMeasure_injective
    simpa only [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
      kernelProbability] using hβ U z
  have hd (x : X) : (Measure.dirac x).toProbabilityMeasure.map i =
      (Measure.dirac (i x)).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
    exact Measure.map_dirac' hi.continuous.measurable x
  apply K.exists_adjoin_intermediate hF haI r har hr β
    (F.kernel_comp_of_endpoint_row_maps a G i hi.isClosedEmbedding.measurableEmbedding e he β hβ)
    (F.endpoint_lift_concentration a G i hi e β hβ hG) ?_ ?_
  · intro U τ hτ φ hφ
    exact G.restrictedGaussianLaw_of_isometric_kernel_map ⟨a, Or.inl rfl⟩
      ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property i hi (e U)
      (e U).isometry.lipschitzWith (β U) (hβ U) τ hτ φ hφ
  · intro S U z x
    have hh := hcross S U z x
    rw [← hb U z, ← hd x, wassersteinOnePrimal_map_eq _ _ hi] at hh
    exact hh
end Bamler.MetricFlow.PastKernelLimit
