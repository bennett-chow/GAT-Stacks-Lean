/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ExtendedEndpointCompatibility
import RicciFlow.Bamler.MetricFlow.PastKernelExtensionCompatibility
/-! # Compatible extended past kernels with every original incoming composition -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
/-- Produce simultaneous kernels into an arbitrary extended past, preserving
all chosen original rows and all cross bounds, and prove composition with every
fixed original incoming endpoint lift. The realized endpoint, original past
family and incoming lifts are fixed before the extension is considered. -/
theorem exists_compatible_pastKernelLimit_with_incoming
    {I J : Set ℝ} (F : MetricFlow.{u} I) (P : MetricFlow.{u} J)
    (hIJ : I ⊆ J) (f : FlowIsometricEmbedding F P hIJ) (a : ℝ)
    (G : MetricFlow.{u} ({a} ∪ (I ∩ Ioi a)))
    {H : ℝ≥0} (hG : G.IsHConcentrated H)
    (hc : G.IsFutureContinuousAt ⟨a, Or.inl rfl⟩)
    (r : ℕ → I) (har : ∀ n, a < (r n : ℝ))
    (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 a))
    (e : ∀ T : {t : I // a < (t : ℝ)},
      F.Slice T.1 ≃ᵢ G.Slice ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩)
    (he : ∀ U V (hUV : U.1 ≤ V.1) z,
      (F.kernel U.1 V.1 hUV z).map (e U) =
        G.kernel ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩
          ⟨V.1, Or.inr ⟨V.1.property, V.property⟩⟩ hUV (e V z))
    (β : ∀ U : {t : I // a < (t : ℝ)},
      Kernel (F.Slice U.1) (G.sliceSupport ⟨a, Or.inl rfl⟩))
    [∀ U, IsMarkovKernel (β U)]
    (hβ : ∀ U z, (β U z).map Subtype.val = G.kernel ⟨a, Or.inl rfl⟩
      ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U z))
    (i : ∀ n, F.Slice (r n) → G.Slice ⟨a, Or.inl rfl⟩)
    (hi : ∀ n, Isometry (i n))
    (hlim : ∀ T : {t : I // a < (t : ℝ)},
      ∃ (N : ℕ) (hN : ∀ n, N ≤ n → r n ≤ T.1), ∀ x,
        Tendsto (fun n => wassersteinOnePrimal
          ((F.kernelProbability (r (n + N)) T.1
            (hN (n + N) (Nat.le_add_left N n)) x).map (i (n + N)))
          (G.kernelProbability ⟨a, Or.inl rfl⟩
            ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩ T.property.le (e T x)))
          atTop (𝓝 0))
    (T : {t : I // a < (t : ℝ)}) (w : F.Slice T.1)
    (K : PastKernelLimit F a (G.sliceSupport ⟨a, Or.inl rfl⟩))
    (hK : ∀ (S : {s : I // (s : ℝ) < a}) (U : {t : I // a < (t : ℝ)})
        (y : F.Slice U.1) (x : G.sliceSupport ⟨a, Or.inl rfl⟩),
        wassersteinOnePrimal (F.kernelProbability S.1 U.1 (S.property.trans U.property).le y)
          (K.kernel S x).toProbabilityMeasure ≤
          wassersteinOnePrimal (G.kernelProbability ⟨a, Or.inl rfl⟩
            ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U y))
            (Measure.dirac x.1).toProbabilityMeasure) :
    ∃ L : PastKernelLimit P a (G.sliceSupport ⟨a, Or.inl rfl⟩),
      (∀ (S : {s : J // (s : ℝ) < a}) (U : {t : I // a < (t : ℝ)})
        (y : F.Slice U.1) (x : G.sliceSupport ⟨a, Or.inl rfl⟩),
        wassersteinOnePrimal (P.kernelProbability S.1 ⟨U.1, hIJ U.1.property⟩
          (S.property.trans U.property).le (f.slice U.1 y))
          (L.kernel S x).toProbabilityMeasure ≤
          wassersteinOnePrimal (G.kernelProbability ⟨a, Or.inl rfl⟩
            ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U y))
            (Measure.dirac x.1).toProbabilityMeasure) ∧
      (∀ S : {s : I // (s : ℝ) < a},
        (K.kernel S).map (f.slice S.1) =
          L.kernel ⟨⟨S.1, hIJ S.1.property⟩, S.property⟩) ∧
      ∀ (S : {s : J // (s : ℝ) < a}) (U : {t : I // a < (t : ℝ)}),
        L.kernel S ∘ₖ β U =
          (P.kernel S.1 ⟨U.1, hIJ U.1.property⟩ (S.property.trans U.property).le).comap
            (f.slice U.1) (f.slice U.1).continuous.measurable := by
  have : CompleteSpace (G.sliceSupport ⟨a, Or.inl rfl⟩) :=
    (G.isClosed_sliceSupport _).completeSpace_coe
  obtain ⟨L, hL, hmap⟩ := F.exists_compatible_pastKernelLimit_in_extension P hIJ f
    a G hG hc r har hr e i hi hlim T w K hK
  refine ⟨L, hL, hmap, ?_⟩
  intro S U
  exact F.kernel_comp_of_endpoint_lifts_in_extension P hIJ f a G hG
    Subtype.val isometry_subtype_coe e he β hβ r har hr S.1 S.property
    (L.kernel S) (hL S) U
end Bamler.MetricFlow
