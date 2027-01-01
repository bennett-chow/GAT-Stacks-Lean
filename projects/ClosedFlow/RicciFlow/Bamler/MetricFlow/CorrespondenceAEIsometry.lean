/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceFlowIsometryRestriction

/-! # Transporting correspondences along almost-everywhere flow isometries

Bamler, *Compactness theory of the space of super Ricci flows*, arXiv 2008.09298v2:
almost-everywhere flow isometries (Definition 3.7), correspondences and the `𝔽`-distance
within a correspondence (Definitions 5.4 and 5.5).

Almost-everywhere flow isometries `e i : G i ≃ F i` carry a correspondence `C` of the flows
`F i` to a correspondence `C.transportAEFlowIsometry e` of the flows `G i` over the same ambient
time set: it keeps the ambient slices, embeds `G i` at the times of `C` that are common times
of `e i`, and composes the embeddings with the slice isometries. The `𝔽`-distance within any
time restriction can only decrease from compatible conjugate heat flows of `F` to those of `G`
when the retained time set is empty: an admissible comparison absorbs the null set of times
missing from `e i` or `e j` into its exceptional set.

This extends the everywhere case `fDistanceWithin_restrictTime_transportFlowIsometry` of
`CorrespondenceFlowIsometryRestriction.lean` (Lane A); the proof of the kernel cost identity
follows `CorrespondenceFlowIsometryDistance.lean`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal Topology

universe u v w

namespace Bamler.MetricFlow.Correspondence

variable {ι : Type w} {I S : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)}
  {G : ∀ i, MetricFlow.{u} (S i)} {A : Set ℝ}

/-- Transport a correspondence backward along almost-everywhere flow isometries `G i → F i`:
the same ambient slices, the embedding times `C.times i ∩ (e i).times`, and the embeddings
`C.embedding i ∘ (e i).iso.slice`. -/
def transportAEFlowIsometry (C : Correspondence.{u, v} F A)
    (e : ∀ i, AEFlowIsometry (G i) (F i)) : Correspondence.{u, v} G A where
  Space := C.Space
  metric := C.metric
  times i := C.times i ∩ (e i).times
  subset_domain i _ ht := (e i).subset_left ht.2
  subset_ambient i _ ht := C.subset_ambient i ht.1
  embedding i t :=
    C.embedding i ⟨t, t.2.1⟩ ∘ (e i).iso.slice ⟨t, t.2.2⟩
  isometry_embedding i t :=
    (C.isometry_embedding i ⟨t, t.2.1⟩).comp ((e i).iso.slice _).isometry

variable (C : Correspondence.{u, v} F A) (e : ∀ i, AEFlowIsometry (G i) (F i))

/-- A common time of a restricted transported correspondence is a common time of the
restricted original correspondence. -/
theorem mem_commonTimes_restrictTime_of_transport {B : Set ℝ} (hBA : B ⊆ A) (i j : ι)
    {t : ℝ} (ht : t ∈ ((C.transportAEFlowIsometry e).restrictTime hBA).commonTimes i j) :
    t ∈ (C.restrictTime hBA).commonTimes i j :=
  ⟨⟨ht.1.1.1, ht.1.2⟩, ⟨ht.2.1.1, ht.2.2⟩⟩

/-- The transported kernel cost is the original kernel cost at the images of the points. -/
theorem transportAEFlowIsometry_kernelTransportCost {B : Set ℝ} (hBA : B ⊆ A) (i j : ι)
    (s t : ((C.transportAEFlowIsometry e).restrictTime hBA).commonTimes i j) (hst : s ≤ t)
    (p : (G i).Slice (((C.transportAEFlowIsometry e).restrictTime hBA).leftTime i j t) ×
      (G j).Slice (((C.transportAEFlowIsometry e).restrictTime hBA).rightTime i j t)) :
    ((C.transportAEFlowIsometry e).restrictTime hBA).kernelTransportCost i j s t hst p =
      (C.restrictTime hBA).kernelTransportCost i j
        ⟨s, mem_commonTimes_restrictTime_of_transport C e hBA i j s.2⟩
        ⟨t, mem_commonTimes_restrictTime_of_transport C e hBA i j t.2⟩ hst
        ((e i).iso.slice ⟨t, t.2.1.1.2⟩ p.1, (e j).iso.slice ⟨t, t.2.2.1.2⟩ p.2) := by
  apply congrArg₂ wassersteinOnePrimal
  · refine ((ProbabilityMeasure.map_map _ (C.measurable_embedding i ⟨s, s.2.1.1.1⟩)
      ((e i).iso.measurable_slice ⟨s, s.2.1.1.2⟩)).symm).trans ?_
    exact congrArg (fun q => q.map (C.embedding i ⟨s, s.2.1.1.1⟩))
      ((e i).iso.map_kernelProbability ⟨s, s.2.1.1.2⟩ ⟨t, t.2.1.1.2⟩ hst p.1)
  · refine ((ProbabilityMeasure.map_map _ (C.measurable_embedding j ⟨s, s.2.2.1.1⟩)
      ((e j).iso.measurable_slice ⟨s, s.2.2.1.2⟩)).symm).trans ?_
    exact congrArg (fun q => q.map (C.embedding j ⟨s, s.2.2.1.1⟩))
      ((e j).iso.map_kernelProbability ⟨s, s.2.2.1.2⟩ ⟨t, t.2.2.1.2⟩ hst p.2)

/-- A conjugate heat flow of `F i` compatible with one of `G i` through `e i` pulls back to it
along the inverse slice isometry at every common time. -/
theorem map_symm_probability_of_compatible (i : ι) (μ : (F i).ConjugateHeatFlow)
    (ν : (G i).ConjugateHeatFlow)
    (h : (e i).iso.mapConjugateHeatFlow (ν.restrict _ (e i).subset_left) =
      μ.restrict _ (e i).subset_right) {t : ℝ} (ht : t ∈ (e i).times) :
    ((μ.restrict _ (e i).subset_right).probability ⟨t, ht⟩ : Measure _).map
        ((e i).iso.slice ⟨t, ht⟩).symm =
      ((ν.restrict _ (e i).subset_left).probability ⟨t, ht⟩ : Measure _) := by
  have h' := congrArg (fun m : ((F i).restrict (e i).subset_right).ConjugateHeatFlow =>
    (m.probability ⟨t, ht⟩ : Measure (((F i).restrict (e i).subset_right).Slice ⟨t, ht⟩))) h
  simp only [FlowIsometry.mapConjugateHeatFlow_probability] at h'
  rw [← h', Measure.map_map ((e i).iso.slice ⟨t, ht⟩).symm.continuous.measurable
    ((e i).iso.measurable_slice ⟨t, ht⟩), IsometryEquiv.symm_comp_self, Measure.map_id]

/-- The times of a restricted original comparison missing from the restricted transported
correspondence are null. -/
theorem volume_diff_commonTimes_transport {B : Set ℝ} (hBA : B ⊆ A) (i j : ι)
    {X : Set ℝ} (hX : X ⊆ (C.restrictTime hBA).commonTimes i j) :
    volume (X \ ((C.transportAEFlowIsometry e).restrictTime hBA).commonTimes i j) = 0 := by
  refine measure_mono_null (t := (I i \ (e i).times) ∪ (I j \ (e j).times)) ?_
    (measure_union_null (e i).null_right (e j).null_right)
  intro t ht
  obtain ⟨⟨hCi, hBi⟩, ⟨hCj, _⟩⟩ := hX ht.1
  by_cases hi : t ∈ (e i).times
  · by_cases hj : t ∈ (e j).times
    · exact absurd ⟨⟨⟨hCi, hi⟩, hBi⟩, ⟨⟨hCj, hj⟩, hBi⟩⟩ ht.2
    · exact Or.inr ⟨C.subset_domain j hCj, hj⟩
  · exact Or.inl ⟨C.subset_domain i hCi, hi⟩

/-- **Null-time absorption.** An admissible comparison with empty retained set in a time
restriction of `C` gives one at the same radius in the same restriction of the transported
correspondence, between compatible conjugate heat flows. Its exceptional set adds the null set
of times at which `e i` or `e j` is not defined; the couplings are pulled back along the
inverse slice isometries. -/
def transportAEComparison {B : Set ℝ} (hBA : B ⊆ A) (i j : ι)
    (μi : (F i).ConjugateHeatFlow) (μj : (F j).ConjugateHeatFlow)
    (νi : (G i).ConjugateHeatFlow) (νj : (G j).ConjugateHeatFlow)
    (hi : (e i).iso.mapConjugateHeatFlow (νi.restrict _ (e i).subset_left) =
      μi.restrict _ (e i).subset_right)
    (hj : (e j).iso.mapConjugateHeatFlow (νj.restrict _ (e j).subset_left) =
      μj.restrict _ (e j).subset_right) {r : ℝ}
    (D : (C.restrictTime hBA).AdmissibleComparison i j μi μj ∅ r) :
    ((C.transportAEFlowIsometry e).restrictTime hBA).AdmissibleComparison i j νi νj ∅ r :=
  let C₁ := (C.transportAEFlowIsometry e).restrictTime hBA
  let N := (B \ D.exceptional) \ C₁.commonTimes i j
  have hN : volume N = 0 :=
    volume_diff_commonTimes_transport C e hBA i j D.defined
  have hdef : B \ (D.exceptional ∪ N) ⊆ C₁.commonTimes i j := fun t ht => by
    by_contra h
    exact ht.2 (Or.inr ⟨⟨ht.1, fun h' => ht.2 (Or.inl h')⟩, h⟩)
  have h0 (t : (B \ (D.exceptional ∪ N) : Set ℝ)) : (t : ℝ) ∈ B \ D.exceptional :=
    ⟨t.2.1, fun h => t.2.2 (Or.inl h)⟩
  let f (t : (B \ (D.exceptional ∪ N) : Set ℝ)) :=
    Prod.map ((e i).iso.slice ⟨t, (hdef t.2).1.1.2⟩).symm
      ((e j).iso.slice ⟨t, (hdef t.2).2.1.2⟩).symm
  have hf (t : (B \ (D.exceptional ∪ N) : Set ℝ)) : Measurable (f t) :=
    ((e i).iso.slice _).symm.continuous.measurable.prodMap
      ((e j).iso.slice _).symm.continuous.measurable
  { positive := D.positive
    exceptional := D.exceptional ∪ N
    measurable_exceptional := D.measurable_exceptional.union (NullMeasurableSet.of_null hN)
    exceptional_subset := union_subset D.exceptional_subset fun _ ht => ht.1.1
    retained := empty_subset _
    defined := hdef
    coupling := fun t => (D.coupling ⟨t, h0 t⟩).map (f t)
    isCoupling := fun t => by
      have h := (D.isCoupling ⟨t, h0 t⟩).map
        ((e i).iso.slice ⟨t, (hdef t.2).1.1.2⟩).symm.continuous.measurable
        ((e j).iso.slice ⟨t, (hdef t.2).2.1.2⟩).symm.continuous.measurable
      exact (congrArg₂ (fun a b => ((D.coupling ⟨t, h0 t⟩).map (f t)).IsCoupling a b)
        (map_symm_probability_of_compatible e i μi νi hi (hdef t.2).1.1.2)
        (map_symm_probability_of_compatible e j μj νj hj (hdef t.2).2.1.2)).mp h
    volume_le := by
      refine (measure_union_le _ _).trans ?_
      rw [hN, add_zero]
      exact D.volume_le
    kernel_cost_le := fun s t hst => by
      calc
        _ = ∫⁻ p, C₁.kernelTransportCost i j ⟨s, hdef s.2⟩ ⟨t, hdef t.2⟩ hst (f t p)
            ∂D.coupling ⟨t, h0 t⟩ :=
          lintegral_map (C₁.measurable_kernelTransportCost i j _ _ hst) (hf t)
        _ = ∫⁻ p, (C.restrictTime hBA).kernelTransportCost i j
            (D.commonTime ⟨s, h0 s⟩) (D.commonTime ⟨t, h0 t⟩) hst p
            ∂D.coupling ⟨t, h0 t⟩ := by
          apply lintegral_congr
          intro p
          rcases p with ⟨x, y⟩
          exact (transportAEFlowIsometry_kernelTransportCost C e hBA i j
              ⟨s, hdef s.2⟩ ⟨t, hdef t.2⟩ hst
              (((e i).iso.slice ⟨t, (hdef t.2).1.1.2⟩).symm x,
                ((e j).iso.slice ⟨t, (hdef t.2).2.1.2⟩).symm y)).trans
            (congrArg ((C.restrictTime hBA).kernelTransportCost i j
              (D.commonTime ⟨s, h0 s⟩) (D.commonTime ⟨t, h0 t⟩) hst)
              (Prod.ext (((e i).iso.slice ⟨t, (hdef t.2).1.1.2⟩).apply_symm_apply x)
                (((e j).iso.slice ⟨t, (hdef t.2).2.1.2⟩).apply_symm_apply y)))
        _ ≤ _ := D.kernel_cost_le ⟨s, h0 s⟩ ⟨t, h0 t⟩ hst }

/-- The `𝔽`-distance with empty retained set within a restriction of the transported
correspondence is at most the one within the same restriction of `C`, for compatible
conjugate heat flows. -/
theorem fDistanceWithin_restrictTime_transportAEFlowIsometry_le {B : Set ℝ} (hBA : B ⊆ A)
    (i j : ι) (μi : (F i).ConjugateHeatFlow) (μj : (F j).ConjugateHeatFlow)
    (νi : (G i).ConjugateHeatFlow) (νj : (G j).ConjugateHeatFlow)
    (hi : (e i).iso.mapConjugateHeatFlow (νi.restrict _ (e i).subset_left) =
      μi.restrict _ (e i).subset_right)
    (hj : (e j).iso.mapConjugateHeatFlow (νj.restrict _ (e j).subset_left) =
      μj.restrict _ (e j).subset_right) :
    ((C.transportAEFlowIsometry e).restrictTime hBA).fDistanceWithin i j νi νj ∅ ≤
      (C.restrictTime hBA).fDistanceWithin i j μi μj ∅ :=
  le_fDistanceWithin fun _ D => fDistanceWithin_le_of_comparison
    (transportAEComparison C e hBA i j μi μj νi νj hi hj D)

end Bamler.MetricFlow.Correspondence
