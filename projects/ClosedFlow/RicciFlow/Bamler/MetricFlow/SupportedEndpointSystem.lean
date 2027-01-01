/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GeneralFutureEndpoint
import RicciFlow.Bamler.MetricFlow.AdjoinIntermediateFromEndpoint
import RicciFlow.Bamler.MetricFlow.EndpointSupportedKernels
import RicciFlow.Bamler.MetricFlow.PastKernelRealization
import RicciFlow.Bamler.MetricFlow.FlowIsometry
/-! # Fixed supported endpoints with compatible incoming and outgoing kernels -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- One fixed supported endpoint and its original incoming/past kernels, together
with a compatible single-time extension. Several-new-time laws are not fields. -/
structure SupportedEndpointSystem {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ) (H : ℝ≥0) where
  /-- The fixed endpoint flow on the new time and original strict future. -/
  ambient : MetricFlow.{u} ({a} ∪ (I ∩ Ioi a))
  /-- The ambient endpoint inherits the original concentration constant. -/
  concentrated : ambient.IsHConcentrated H
  /-- Universal future continuity at the ambient endpoint. -/
  futureContinuous : ambient.IsFutureContinuousAt ⟨a, Or.inl rfl⟩
  /-- Original times used for the endpoint realization. -/
  approach : ℕ → I
  /-- Every realizing time lies strictly above the new endpoint. -/
  above : ∀ n, a < (approach n : ℝ)
  /-- The original realizing times converge to the new time. -/
  tendsTo : Tendsto (fun n => (approach n : ℝ)) atTop (𝓝 a)
  /-- Surjective isometries from every original future slice. -/
  futureIso : ∀ U : {t : I // a < (t : ℝ)},
    F.Slice U.1 ≃ᵢ ambient.Slice ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩
  /-- All original future kernels agree under the slice isometries. -/
  futureKernelMap : ∀ U V (hUV : U.1 ≤ V.1) z,
    (F.kernel U.1 V.1 hUV z).map (futureIso U) =
      ambient.kernel ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩
        ⟨V.1, Or.inr ⟨V.1.property, V.property⟩⟩ hUV (futureIso V z)
  /-- Whole-slice isometric realizations in the ambient endpoint slice. -/
  realization : ∀ n, F.Slice (approach n) → ambient.Slice ⟨a, Or.inl rfl⟩
  /-- Every realization preserves distances. -/
  realization_isometry : ∀ n, Isometry (realization n)
  /-- Every original terminal kernel converges in transport, with a point-independent tail. -/
  realizes : ∀ T : {t : I // a < (t : ℝ)},
    ∃ (N : ℕ) (hN : ∀ n, N ≤ n → approach n ≤ T.1), ∀ x,
      Tendsto (fun n => wassersteinOnePrimal
        ((F.kernelProbability (approach (n + N)) T.1
          (hN (n + N) (Nat.le_add_left N n)) x).map (realization (n + N)))
        (ambient.kernelProbability ⟨a, Or.inl rfl⟩
          ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩ T.property.le (futureIso T x)))
        atTop (𝓝 0)
  /-- One original time strictly above the new endpoint. -/
  futureTime : {t : I // a < (t : ℝ)}
  /-- An actual point in the retained original future slice. -/
  futurePoint : F.Slice futureTime.1
  /-- One simultaneously approximated past-kernel family on the intrinsic support. -/
  past : PastKernelLimit F a (ambient.sliceSupport ⟨a, Or.inl rfl⟩)
  /-- Every original past row satisfies the ambient Dirac comparison. -/
  past_cross : ∀ (S : {s : I // (s : ℝ) < a}) (U : {t : I // a < (t : ℝ)})
      (z : F.Slice U.1) (x : ambient.sliceSupport ⟨a, Or.inl rfl⟩),
    wassersteinOnePrimal (F.kernelProbability S.1 U.1 (S.property.trans U.property).le z)
      (past.kernel S x).toProbabilityMeasure ≤
      wassersteinOnePrimal (ambient.kernelProbability ⟨a, Or.inl rfl⟩
        ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (futureIso U z))
        (Measure.dirac x.1).toProbabilityMeasure
  /-- Incoming probability kernels on the fixed intrinsic support. -/
  incoming : ∀ U : {t : I // a < (t : ℝ)},
    Kernel (F.Slice U.1) (ambient.sliceSupport ⟨a, Or.inl rfl⟩)
  /-- Every incoming kernel is Markov. -/
  incoming_markov : ∀ U, IsMarkovKernel (incoming U)
  /-- Inclusion into the ambient slice recovers its original incoming rows. -/
  incoming_map : ∀ U z, (incoming U z).map Subtype.val = ambient.kernel ⟨a, Or.inl rfl⟩
    ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (futureIso U z)
  /-- Every incoming row has full support on the intrinsic support. -/
  incoming_positive : ∀ U z, (incoming U z).IsOpenPosMeasure
  /-- One compatible metric flow on the full original domain and this endpoint. -/
  extension : MetricFlow.{u} ({a} ∪ I)
  /-- The single-time extension has the original concentration constant. -/
  extension_concentrated : extension.IsHConcentrated H
  /-- The fixed support is isometric to the new slice of the single-time extension. -/
  newIso : (ambient.sliceSupport ⟨a, Or.inl rfl⟩) ≃ᵢ extension.Slice ⟨a, Or.inl rfl⟩
  /-- The original flow embeds into the single-time extension with its kernels. -/
  embedding : FlowIsometricEmbedding F extension (fun _ ht => Or.inr ht)
  /-- The new-slice isometry preserves all original incoming rows. -/
  incoming_extension : ∀ U z, (incoming U z).map newIso =
    extension.kernel ⟨a, Or.inl rfl⟩ ⟨U.1, Or.inr U.1.property⟩ U.property.le
      (embedding.slice U.1 z)
  /-- The old-slice embeddings preserve all outgoing rows. -/
  past_extension : ∀ S x, (past.kernel S x).map (embedding.slice S.1) =
    extension.kernel ⟨S.1, Or.inr S.1.property⟩ ⟨a, Or.inl rfl⟩ S.property.le (newIso x)
attribute [instance] SupportedEndpointSystem.incoming_markov

/-- Construct one fixed endpoint system from an original future point. All ambient,
incoming, past and single-time-extension witnesses are chosen together. -/
theorem exists_supportedEndpointSystem
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    {a : ℝ} (ha : a ∈ rightLimitClosure I) (haI : a ∉ I)
    (T : {t : I // a < (t : ℝ)}) (w : F.Slice T.1) :
    Nonempty (SupportedEndpointSystem F a H) := by
  obtain ⟨r, _, har, hr, G, hG, hc, _, e, he, i, hi, hlim⟩ :=
    F.exists_future_continuous_endpoint_of_future_point hF ha haI T.1 T.property w
  let : CompleteSpace (G.sliceSupport ⟨a, Or.inl rfl⟩) :=
    (G.isClosed_sliceSupport _).completeSpace_coe
  obtain ⟨β, hβ, hβmap, hβpos⟩ := F.exists_endpoint_support_lifts a G e
  let : ∀ U, IsMarkovKernel (β U) := hβ
  obtain ⟨K, hK⟩ := F.exists_pastKernelLimit_of_endpoint_realization a G hG (hc.future G _)
    r har hr e i hi hlim T w
  obtain ⟨P, hP, j, f, hold, hin, hout⟩ :=
    K.exists_adjoin_intermediate_of_endpoint_lifts hF haI G hG
      Subtype.val isometry_subtype_coe e he β hβmap r har hr hK
  let emb : FlowIsometricEmbedding F P (fun _ ht => Or.inr ht) := ⟨f, hold⟩
  exact ⟨{ ambient := G
           concentrated := hG
           futureContinuous := hc.future G _
           approach := r
           above := har
           tendsTo := hr
           futureIso := e
           futureKernelMap := he
           realization := i
           realization_isometry := hi
           realizes := hlim
           futureTime := T
           futurePoint := w
           past := K
           past_cross := hK
           incoming := β
           incoming_markov := hβ
           incoming_map := hβmap
           incoming_positive := hβpos
           extension := P
           extension_concentrated := hP
           newIso := j
           embedding := emb
           incoming_extension := hin
           past_extension := hout }⟩
end Bamler.MetricFlow
namespace Bamler.MetricFlow.SupportedEndpointSystem
variable {I : Set ℝ} {F : MetricFlow.{u} I} {H : ℝ≥0} {a : ℝ}
/-- The fixed intrinsic support of an endpoint system. -/
abbrev Slice (A : SupportedEndpointSystem F a H) := A.ambient.sliceSupport ⟨a, Or.inl rfl⟩
instance completeSpace (A : SupportedEndpointSystem F a H) : CompleteSpace A.Slice :=
  (A.ambient.isClosed_sliceSupport _).completeSpace_coe

/-- The retained original future point gives a probability row on the fixed support. -/
theorem slice_nonempty (A : SupportedEndpointSystem F a H) : Nonempty A.Slice :=
  (A.incoming A.futureTime A.futurePoint).toProbabilityMeasure.nonempty
end Bamler.MetricFlow.SupportedEndpointSystem
