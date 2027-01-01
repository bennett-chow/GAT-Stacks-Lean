/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportConjugate
import RicciFlow.Bamler.MetricFlow.Pair
import RicciFlow.MeasureTheory.Measure.SupportClosedEmbedding
/-! # The metric flow pair of the past of a point
For a point `x₀` at a time `t₀` of a metric flow, the conjugate heat kernel `ν_{x₀;·}` on the
strict past, restricted to the intrinsic support flow, has full support at every time: every
strictly future kernel has the same support. This gives the metric flow pair
`(𝒳_{≤ t₀}, (ν_{x₀;t})_{t < t₀})` of journal Section 6.8 and Definition 6.22, over the closed past
`I ∩ (-∞, t₀]`, defined at every time except the terminal one (a single, null time). Its slices
are isometrically included in the original slices, and its probabilities are exactly the
original backward kernels from `x₀`.

For a point of a metric flow PAIR over an ambient time set `I`, whose flow lives only on the
conull actual times, the journal's pair of the past is taken over the closed past of the
AMBIENT time set: `MetricFlowPair.pointedPast`, an instance of `MetricFlow.pointedPastPairIn`
(the same support flow and kernels over any conull enlargement of the time domain). Its data
agree with `MetricFlow.pointedPastPair` of the flow; only the ambient time set is larger, so that
windows of the ambient interval remain available even when the actual times contain no interval.
-/
open MeasureTheory ProbabilityTheory Set
universe u
noncomputable section
namespace Bamler.MetricFlow
variable {I : Set ℝ} (F : MetricFlow.{u} I)

/-- The support rows of the backward kernel from any later point have full support on the
support flow. -/
theorem support_supportKernelProbability (s t : I) (hst : s < t) (x : F.Slice t) :
    (F.supportKernelProbability s t hst x : Measure (F.supportFlow.Slice s)).support = univ := by
  have hemb : Topology.IsClosedEmbedding (Subtype.val : F.supportFlow.Slice s → F.Slice s) :=
    (F.isClosed_sliceSupport s).isClosedEmbedding_subtypeVal
  have hsupp : Subtype.val ''
      (F.supportKernelProbability s t hst x : Measure (F.supportFlow.Slice s)).support =
        F.sliceSupport s :=
    ((Measure.support_map_of_isClosedEmbedding _ hemb).symm.trans
      (congrArg Measure.support (F.map_supportKernelProbability s t hst x))).trans
      (sliceSupport_eq_kernel_support F s t hst x).symm
  refine eq_univ_of_forall fun z => ?_
  have hz : (Subtype.val : F.supportFlow.Slice s → F.Slice s) z ∈ Subtype.val ''
      (F.supportKernelProbability s t hst x : Measure (F.supportFlow.Slice s)).support :=
    hsupp.symm ▸ z.property
  obtain ⟨w, hw, hwz⟩ := hz
  exact Subtype.ext hwz ▸ hw

/-- The metric flow pair of the strict past of a point `x₀ ∈ 𝒳_{t₀}`: the intrinsic support
flow with the conjugate heat kernel `ν_{x₀;·}`, over the closed past `I ∩ (-∞, t₀]`, defined at
every time except `t₀`. -/
def pointedPastPair (t₀ : I) (x₀ : F.Slice t₀) : MetricFlowPair.{u} (I ∩ Iic (t₀ : ℝ)) where
  times := I ∩ Iio (t₀ : ℝ)
  subset := inter_subset_inter_right _ Iio_subset_Iic_self
  null_compl := by
    refine measure_mono_null (fun t ht => ?_) (measure_singleton (t₀ : ℝ))
    exact le_antisymm ht.1.2 (not_lt.mp fun h => ht.2 ⟨ht.1.1, h⟩)
  flow := F.supportFlow.restrict inter_subset_left
  conjugate := F.supportConjugateHeatKernel t₀ x₀
  fullSupport s := F.support_supportKernelProbability ⟨s, s.2.1⟩ t₀ s.2.2 x₀

variable (t₀ : I) (x₀ : F.Slice t₀)

@[simp] theorem pointedPastPair_times : (F.pointedPastPair t₀ x₀).times = I ∩ Iio (t₀ : ℝ) :=
  rfl

/-- The slices of the pointed past pair are isometrically included in the original slices. -/
theorem isometry_pointedPastPair_slice (s : (F.pointedPastPair t₀ x₀).times) :
    Isometry (Subtype.val : (F.pointedPastPair t₀ x₀).flow.Slice s → F.Slice ⟨s, s.2.1⟩) :=
  F.supportFlow_isometry ⟨s, s.2.1⟩

/-- The probabilities of the pointed past pair are exactly the original backward kernels from
`x₀`. -/
theorem map_pointedPastPair_probability (s : (F.pointedPastPair t₀ x₀).times) :
    ((F.pointedPastPair t₀ x₀).conjugate.probability s).toMeasure.map
        (Subtype.val : (F.pointedPastPair t₀ x₀).flow.Slice s → F.Slice ⟨s, s.2.1⟩) =
      F.kernel ⟨s, s.2.1⟩ t₀ (le_of_lt s.2.2) x₀ :=
  F.supportConjugateHeatKernel_map_probability t₀ x₀ s

section Ambient

variable {K : Set ℝ}

/-- The metric flow pair of the strict past of `x₀ ∈ 𝒳_{t₀}` over the closed past
`K ∩ (-∞, t₀]` of a conull enlargement `K ⊇ I` of the time domain: the same support flow and
conjugate heat kernel `ν_{x₀;·}` as `pointedPastPair`, defined at every time of `I` before
`t₀`. -/
def pointedPastPairIn (hIK : I ⊆ K) (hnull : volume (K \ I) = 0) (t₀ : I) (x₀ : F.Slice t₀) :
    MetricFlowPair.{u} (K ∩ Iic (t₀ : ℝ)) where
  times := I ∩ Iio (t₀ : ℝ)
  subset _ ht := ⟨hIK ht.1, Iio_subset_Iic_self ht.2⟩
  null_compl := by
    refine measure_mono_null (fun t ht => ?_)
      (measure_union_null hnull (measure_singleton (t₀ : ℝ)))
    by_cases htI : t ∈ I
    · exact Or.inr (le_antisymm ht.1.2 (not_lt.mp fun h => ht.2 ⟨htI, h⟩))
    · exact Or.inl ⟨ht.1.1, htI⟩
  flow := F.supportFlow.restrict inter_subset_left
  conjugate := F.supportConjugateHeatKernel t₀ x₀
  fullSupport s := F.support_supportKernelProbability ⟨s, s.2.1⟩ t₀ s.2.2 x₀

variable (hIK : I ⊆ K) (hnull : volume (K \ I) = 0)

@[simp] theorem pointedPastPairIn_times :
    (F.pointedPastPairIn hIK hnull t₀ x₀).times = I ∩ Iio (t₀ : ℝ) := rfl

/-- Over the time domain itself, the pointed past pair is `pointedPastPair`. -/
theorem pointedPastPairIn_self (h : volume (I \ I) = 0) :
    F.pointedPastPairIn subset_rfl h t₀ x₀ = F.pointedPastPair t₀ x₀ := rfl

/-- The flow of the pointed past pair over an enlarged ambient time set is the flow of
`pointedPastPair`. -/
theorem pointedPastPairIn_flow :
    (F.pointedPastPairIn hIK hnull t₀ x₀).flow = (F.pointedPastPair t₀ x₀).flow := rfl

/-- The conjugate heat flow of the pointed past pair over an enlarged ambient time set is that of
`pointedPastPair`. -/
theorem pointedPastPairIn_conjugate :
    (F.pointedPastPairIn hIK hnull t₀ x₀).conjugate = (F.pointedPastPair t₀ x₀).conjugate := rfl

/-- On every window of the closed past of the time domain, the restrictions of the pointed past
pairs over the time domain and over an enlarged ambient time set are the same pair. -/
theorem restrict_pointedPastPairIn {W : Set ℝ} (hW : W ⊆ I ∩ Iic (t₀ : ℝ)) :
    (F.pointedPastPairIn hIK hnull t₀ x₀).restrict
        (hW.trans (inter_subset_inter_left _ hIK)) =
      (F.pointedPastPair t₀ x₀).restrict hW := rfl

end Ambient
end Bamler.MetricFlow

namespace Bamler.MetricFlowPair
open MetricFlow
variable {I : Set ℝ} (P : MetricFlowPair.{u} I) (t₀ : P.times) (x₀ : P.flow.Slice t₀)

/-- The pair of the past `(𝒳_{≤ t₀}, (ν_{x₀;t})_{t < t₀})` of a point `x₀ ∈ 𝒳_{t₀}` of a metric
flow pair over `I` (journal Section 6.8, Definition 6.22): the support flow with the conjugate
heat kernel of `x₀`, over the closed past `I ∩ (-∞, t₀]` of the ORIGINAL AMBIENT time set, and
defined at the actual times before `t₀`. -/
def pointedPast : MetricFlowPair.{u} (I ∩ Iic (t₀ : ℝ)) :=
  P.flow.pointedPastPairIn P.subset P.null_compl t₀ x₀

@[simp] theorem pointedPast_times : (P.pointedPast t₀ x₀).times = P.times ∩ Iio (t₀ : ℝ) :=
  rfl

/-- The flow of the pair of the past of a point of a pair is that of `pointedPastPair`. -/
theorem pointedPast_flow : (P.pointedPast t₀ x₀).flow = (P.flow.pointedPastPair t₀ x₀).flow :=
  rfl

/-- The conjugate heat flow of the pair of the past of a point of a pair is that of
`pointedPastPair`. -/
theorem pointedPast_conjugate :
    (P.pointedPast t₀ x₀).conjugate = (P.flow.pointedPastPair t₀ x₀).conjugate := rfl

/-- On every window of actual times, the pair of the past of a point of a pair restricts to the
same pair as `pointedPastPair` of its flow. -/
theorem restrict_pointedPast {W : Set ℝ} (hW : W ⊆ P.times ∩ Iic (t₀ : ℝ)) :
    (P.pointedPast t₀ x₀).restrict (hW.trans (inter_subset_inter_left _ P.subset)) =
      (P.flow.pointedPastPair t₀ x₀).restrict hW := rfl

/-- The slices of the pair of the past are isometrically included in the original slices. -/
theorem isometry_pointedPast_slice (s : (P.pointedPast t₀ x₀).times) :
    Isometry (Subtype.val : (P.pointedPast t₀ x₀).flow.Slice s → P.flow.Slice ⟨s, s.2.1⟩) :=
  P.flow.supportFlow_isometry ⟨s, s.2.1⟩

/-- The probabilities of the pair of the past are exactly the original backward kernels from
`x₀`. -/
theorem map_pointedPast_probability (s : (P.pointedPast t₀ x₀).times) :
    ((P.pointedPast t₀ x₀).conjugate.probability s).toMeasure.map
        (Subtype.val : (P.pointedPast t₀ x₀).flow.Slice s → P.flow.Slice ⟨s, s.2.1⟩) =
      P.flow.kernel ⟨s, s.2.1⟩ t₀ (le_of_lt s.2.2) x₀ :=
  P.flow.supportConjugateHeatKernel_map_probability t₀ x₀ s

end Bamler.MetricFlowPair
