/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairIntrinsicDistance
import RicciFlow.Bamler.MetricFlow.PairSingletonSlice
import RicciFlow.Bamler.MetricFlow.SingletonConjugateFlow
import RicciFlow.Bamler.MetricFlow.CorrespondenceTerminalDomination
import RicciFlow.Bamler.MetricFlow.CorrespondenceWindow

/-!
# Singleton slices: adding or removing a retained time

Journal Lemma 5.8 (pp. 1191-1192; arXiv `Lem_d_IF_star_remove_t_max`). If two metric flow pairs
over `I` have singleton slices at `t_max = max I`, then `d_F^J = d_F^{J ∪ {t_max}}`, in particular
`d_F = d_F^{t_max}`, and `d_F^{t_max}` equals `d_F` of the restrictions to `I \ {t_max}`.

The source proof replaces a correspondence `C` by a correspondence `C'` in which the two
terminal points are mapped to the same point. Here `Correspondence.insertPoint` is that actual
modification: the ambient slice at `t₀` is replaced by a one-point space, both singleton slices
are embedded there, and every other ambient slice, embedding time and embedding is unchanged.
`AdmissibleComparison.insertPoint` produces, from any actual comparison of radius `r`, an actual
comparison in `C'` of the same radius retaining `t₀`. Its exceptional set is the original one
with `t₀` removed, and its couplings are the original couplings at every original
nonexceptional time. The comparison at the new pairs `(s, t₀)` uses the identity
`ν_{x;s} = μ_s` for the singleton point `x` (Remark 5.3) and the equal-time ambient bound
(Claim 6.16.1 with `s = t`).

Source discrepancy: the maximality of `t₀` is not used. The identities hold at every time `t₀`
at which both pairs have singleton slices, and the source statement is the case `t₀ = max I`.
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal

universe u v w

noncomputable section

namespace Bamler.MetricFlow

/-- A slice at a time equal to a time with a singleton slice is a singleton. -/
theorem subsingleton_slice_of_eq {J : Set ℝ} (G : MetricFlow.{u} J) {s t : J} (h : s = t)
    [Subsingleton (G.Slice t)] : Subsingleton (G.Slice s) := by
  subst h
  infer_instance

namespace Correspondence

variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A B : Set ℝ}

/-- The ambient fiber at time `t` of the singleton-time modification at `t₀`. -/
private structure PointFiber (C : Correspondence.{u, v} F A) (t₀ t : ℝ) where
  /-- The new ambient slice. -/
  Space : Type v
  /-- Its metric. -/
  metric : MetricSpace Space
  /-- At an original ambient time other than `t₀`, the identification of the old fiber. -/
  map : ∀ h : t ∈ A, t ≠ t₀ → C.Space ⟨t, h⟩ → Space
  /-- The identification preserves distance. -/
  isometry_map : ∀ h h', Isometry (map h h')
  /-- At `t₀`, the common point. -/
  point : t = t₀ → Space
  /-- At `t₀`, the fiber is a single point. -/
  subsingleton : t = t₀ → Subsingleton Space

attribute [instance] PointFiber.metric

/-- The fibers of the singleton-time modification: one point at `t₀`, the original fiber at
every other original ambient time, and an empty fiber elsewhere. -/
private def pointFiber (C : Correspondence.{u, v} F A) (t₀ t : ℝ) : PointFiber C t₀ t := by
  classical
  by_cases h₀ : t = t₀
  · exact ⟨PUnit, inferInstance, fun _ h => absurd h₀ h, fun _ h => absurd h₀ h,
      fun _ => PUnit.unit, fun _ => inferInstance⟩
  · by_cases hA : t ∈ A
    · exact ⟨C.Space ⟨t, hA⟩, inferInstance, fun _ _ => id, fun _ _ => isometry_id,
        fun h => absurd h h₀, fun h => absurd h h₀⟩
    · exact ⟨ULift.{v} Empty, inferInstance, fun h => absurd h hA, fun h => absurd h hA,
        fun h => absurd h h₀, fun h => absurd h h₀⟩

/-- **The correspondence of journal Lemma 5.8.** Given a time `t₀` at which every flow has a
singleton slice, replace the ambient slice at `t₀` by one point, add `t₀` to every embedding
domain, and map every singleton slice to that point. All other ambient slices, embedding times
and embeddings are the original ones. -/
def insertPoint (C : Correspondence.{u, v} F A) (t₀ : ℝ) (hAB : A ⊆ B) (ht₀B : t₀ ∈ B)
    (hI : ∀ i, t₀ ∈ I i) (hsub : ∀ i, Subsingleton ((F i).Slice ⟨t₀, hI i⟩)) :
    Correspondence.{u, v} F B where
  Space t := (pointFiber C t₀ t).Space
  metric t := (pointFiber C t₀ t).metric
  times i := insert t₀ (C.times i)
  subset_domain i := insert_subset (hI i) (C.subset_domain i)
  subset_ambient i := insert_subset ht₀B ((C.subset_ambient i).trans hAB)
  embedding i t := if h : (t : ℝ) = t₀ then fun _ => (pointFiber C t₀ t).point h
    else fun x => (pointFiber C t₀ t).map (C.subset_ambient i (t.2.resolve_left h)) h
      (C.embedding i ⟨t, t.2.resolve_left h⟩ x)
  isometry_embedding i t := by
    by_cases h : (t : ℝ) = t₀
    · rw [dite_eq_left h]
      have := hsub i
      have : Subsingleton ((F i).Slice ⟨t, insert_subset (hI i) (C.subset_domain i) t.2⟩) :=
        subsingleton_slice_of_eq (F i) (t := ⟨t₀, hI i⟩) (Subtype.ext h)
      exact isometry_subsingleton
    · rw [dite_eq_right h]
      exact ((pointFiber C t₀ t).isometry_map _ h).comp (C.isometry_embedding i _)

variable (C : Correspondence.{u, v} F A) (t₀ : ℝ) (hAB : A ⊆ B) (ht₀B : t₀ ∈ B)
  (hI : ∀ i, t₀ ∈ I i) (hsub : ∀ i, Subsingleton ((F i).Slice ⟨t₀, hI i⟩))

/-- The modified correspondence embeds each flow at its original times and at `t₀`. -/
@[simp] theorem insertPoint_times (i : ι) :
    (C.insertPoint t₀ hAB ht₀B hI hsub).times i = insert t₀ (C.times i) := rfl

/-- The modified correspondence is fully defined at `t₀` and wherever the original one is. -/
theorem IsFullyDefinedOn.insertPoint {J : Set ℝ} (hC : C.IsFullyDefinedOn J) :
    (C.insertPoint t₀ hAB ht₀B hI hsub).IsFullyDefinedOn (insert t₀ J) :=
  fun i => insert_subset_insert (hC i)

/-- In the modified correspondence, the singleton slices of any two flows at `t₀` are mapped to
the same ambient point. -/
theorem insertPoint_embedding_eq (i j : ι) (x : (F i).Slice ⟨t₀, hI i⟩)
    (y : (F j).Slice ⟨t₀, hI j⟩) :
    (C.insertPoint t₀ hAB ht₀B hI hsub).embedding i ⟨t₀, mem_insert t₀ _⟩ x =
      (C.insertPoint t₀ hAB ht₀B hI hsub).embedding j ⟨t₀, mem_insert t₀ _⟩ y :=
  ((pointFiber C t₀ t₀).subsingleton rfl).elim _ _

/-- Away from `t₀` the modified embeddings are the original ones followed by the fiber
identification, which is an isometry. -/
private theorem insertPoint_embedding_of_ne (i : ι)
    (t : (C.insertPoint t₀ hAB ht₀B hI hsub).times i) (h : (t : ℝ) ≠ t₀) :
    (C.insertPoint t₀ hAB ht₀B hI hsub).embedding i t =
      (pointFiber C t₀ t).map (C.subset_ambient i (t.2.resolve_left h)) h ∘
        C.embedding i ⟨t, t.2.resolve_left h⟩ := by
  exact (dite_eq_right h).trans rfl

/-- Away from `t₀` the modified kernel transport costs are the original ones. -/
theorem insertPoint_kernelTransportCost_of_ne (i j : ι)
    (s t : (C.insertPoint t₀ hAB ht₀B hI hsub).commonTimes i j) (hst : s ≤ t)
    (hs : (s : ℝ) ≠ t₀) (ht : (t : ℝ) ≠ t₀)
    (p : (F i).Slice ((C.insertPoint t₀ hAB ht₀B hI hsub).leftTime i j t) ×
      (F j).Slice ((C.insertPoint t₀ hAB ht₀B hI hsub).rightTime i j t)) :
    (C.insertPoint t₀ hAB ht₀B hI hsub).kernelTransportCost i j s t hst p =
      C.kernelTransportCost i j ⟨s, s.2.1.resolve_left hs, s.2.2.resolve_left hs⟩
        ⟨t, t.2.1.resolve_left ht, t.2.2.resolve_left ht⟩ hst p := by
  unfold kernelTransportCost
  rw [insertPoint_embedding_of_ne C t₀ hAB ht₀B hI hsub i ⟨s, s.2.1⟩ hs,
    insertPoint_embedding_of_ne C t₀ hAB ht₀B hI hsub j ⟨s, s.2.2⟩ hs]
  exact wassersteinOnePrimal_map_comp_isometry _ _ (C.isometry_embedding i _)
    (C.isometry_embedding j _) ((pointFiber C t₀ s).isometry_map _ hs)

/-- Every modified kernel transport cost ending at the one-point slice `t₀` vanishes. -/
theorem insertPoint_kernelTransportCost_of_eq (i j : ι)
    (s t : (C.insertPoint t₀ hAB ht₀B hI hsub).commonTimes i j) (hst : s ≤ t)
    (hs : (s : ℝ) = t₀)
    (p : (F i).Slice ((C.insertPoint t₀ hAB ht₀B hI hsub).leftTime i j t) ×
      (F j).Slice ((C.insertPoint t₀ hAB ht₀B hI hsub).rightTime i j t)) :
    (C.insertPoint t₀ hAB ht₀B hI hsub).kernelTransportCost i j s t hst p = 0 := by
  apply le_antisymm _ bot_le
  refine (wassersteinOnePrimal_le_cost _ _ (Measure.isCoupling_prod _ _)).trans (le_of_eq ?_)
  refine (lintegral_congr (g := fun _ => 0) fun q => ?_).trans lintegral_zero
  rw [@Subsingleton.elim _ ((pointFiber C t₀ s).subsingleton hs) q.1 q.2, edist_self]

/-- Every modified nonexceptional time has both modified embeddings: at `t₀` by construction,
elsewhere because it is an original nonexceptional time. -/
theorem insertPoint_defined (hBA : B ⊆ insert t₀ A) {i j : ι} {E : Set ℝ}
    (hdef : A \ E ⊆ C.commonTimes i j) :
    B \ (E \ {t₀}) ⊆ (C.insertPoint t₀ hAB ht₀B hI hsub).commonTimes i j := by
  intro t ht
  by_cases h : t = t₀
  · exact ⟨Or.inl h, Or.inl h⟩
  · have hA : t ∈ A := (hBA ht.1).resolve_left h
    have hE : t ∉ E := fun hE => ht.2 ⟨hE, h⟩
    exact ⟨Or.inr (hdef ⟨hA, hE⟩).1, Or.inr (hdef ⟨hA, hE⟩).2⟩

variable {i j : ι} {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {J : Set ℝ}
  {r : ℝ}

/-- At a pair `(s, t₀)` with `s` an original nonexceptional time, every modified kernel
transport cost is at most the comparison radius: the singleton kernels are the distinguished
probabilities `μ_s, ν_s` (journal Remark 5.3), whose ambient transport distance is bounded by
the original equal-time comparison at `s` (journal Remark 5.6). -/
theorem insertPoint_kernelTransportCost_le (D : C.AdmissibleComparison i j μ ν J r)
    (s t : (C.insertPoint t₀ hAB ht₀B hI hsub).commonTimes i j) (hst : s ≤ t)
    (hs : (s : ℝ) ∈ A \ D.exceptional) (hs₀ : (s : ℝ) ≠ t₀) (ht : (t : ℝ) = t₀)
    (p : (F i).Slice ((C.insertPoint t₀ hAB ht₀B hI hsub).leftTime i j t) ×
      (F j).Slice ((C.insertPoint t₀ hAB ht₀B hI hsub).rightTime i j t)) :
    (C.insertPoint t₀ hAB ht₀B hI hsub).kernelTransportCost i j s t hst p ≤
      ENNReal.ofReal r := by
  have := hsub i
  have := hsub j
  have : Subsingleton ((F i).Slice ((C.insertPoint t₀ hAB ht₀B hI hsub).leftTime i j t)) :=
    subsingleton_slice_of_eq (F i) (t := ⟨t₀, hI i⟩) (Subtype.ext ht)
  have : Subsingleton ((F j).Slice ((C.insertPoint t₀ hAB ht₀B hI hsub).rightTime i j t)) :=
    subsingleton_slice_of_eq (F j) (t := ⟨t₀, hI j⟩) (Subtype.ext ht)
  have hμ : (F i).kernelProbability ((C.insertPoint t₀ hAB ht₀B hI hsub).leftTime i j s)
      ((C.insertPoint t₀ hAB ht₀B hI hsub).leftTime i j t) hst p.1 =
        μ.probability ((C.insertPoint t₀ hAB ht₀B hI hsub).leftTime i j s) :=
    Subtype.ext (μ.probability_eq_kernel_of_subsingleton _ p.1 _ hst).symm
  have hν : (F j).kernelProbability ((C.insertPoint t₀ hAB ht₀B hI hsub).rightTime i j s)
      ((C.insertPoint t₀ hAB ht₀B hI hsub).rightTime i j t) hst p.2 =
        ν.probability ((C.insertPoint t₀ hAB ht₀B hI hsub).rightTime i j s) :=
    Subtype.ext (ν.probability_eq_kernel_of_subsingleton _ p.2 _ hst).symm
  unfold kernelTransportCost
  rw [hμ, hν, insertPoint_embedding_of_ne C t₀ hAB ht₀B hI hsub i ⟨s, s.2.1⟩ hs₀,
    insertPoint_embedding_of_ne C t₀ hAB ht₀B hI hsub j ⟨s, s.2.2⟩ hs₀]
  refine (le_of_eq (wassersteinOnePrimal_map_comp_isometry _ _ (C.isometry_embedding i _)
    (C.isometry_embedding j _) ((pointFiber C t₀ s).isometry_map _ hs₀))).trans ?_
  exact (wassersteinOnePrimal_le_lintegral_kernelTransportCost C i j μ ν (D.commonTime ⟨s, hs⟩)
    (D.commonTime ⟨s, hs⟩) le_rfl (D.isCoupling ⟨s, hs⟩)).trans
    (D.kernel_cost_le ⟨s, hs⟩ ⟨s, hs⟩ le_rfl)

open Classical in
/-- The couplings of the modified comparison: the original coupling at every original
nonexceptional time, and the product coupling at `t₀` if `t₀` was not such a time. -/
private def insertPointCoupling (D : C.AdmissibleComparison i j μ ν J r)
    (hBA : B ⊆ insert t₀ A) (t : (B \ (D.exceptional \ {t₀}) : Set ℝ)) :
    Measure ((F i).Slice ((C.insertPoint t₀ hAB ht₀B hI hsub).leftTime i j
        ⟨t, insertPoint_defined C t₀ hAB ht₀B hI hsub hBA D.defined t.2⟩) ×
      (F j).Slice ((C.insertPoint t₀ hAB ht₀B hI hsub).rightTime i j
        ⟨t, insertPoint_defined C t₀ hAB ht₀B hI hsub hBA D.defined t.2⟩)) :=
  if h : (t : ℝ) ∈ A \ D.exceptional then D.coupling ⟨t, h⟩
    else (μ.probability ((C.insertPoint t₀ hAB ht₀B hI hsub).leftTime i j
        ⟨t, insertPoint_defined C t₀ hAB ht₀B hI hsub hBA D.defined t.2⟩) :
          Measure ((F i).Slice _)).prod
      (ν.probability ((C.insertPoint t₀ hAB ht₀B hI hsub).rightTime i j
        ⟨t, insertPoint_defined C t₀ hAB ht₀B hI hsub hBA D.defined t.2⟩) :
          Measure ((F j).Slice _))

/-- The modified couplings have the distinguished probabilities as marginals. -/
private theorem insertPointCoupling_isCoupling (D : C.AdmissibleComparison i j μ ν J r)
    (hBA : B ⊆ insert t₀ A) (t : (B \ (D.exceptional \ {t₀}) : Set ℝ)) :
    (insertPointCoupling C t₀ hAB ht₀B hI hsub D hBA t).IsCoupling
      (μ.probability ((C.insertPoint t₀ hAB ht₀B hI hsub).leftTime i j
        ⟨t, insertPoint_defined C t₀ hAB ht₀B hI hsub hBA D.defined t.2⟩))
      (ν.probability ((C.insertPoint t₀ hAB ht₀B hI hsub).rightTime i j
        ⟨t, insertPoint_defined C t₀ hAB ht₀B hI hsub hBA D.defined t.2⟩)) := by
  by_cases h : (t : ℝ) ∈ A \ D.exceptional
  · have hc : insertPointCoupling C t₀ hAB ht₀B hI hsub D hBA t = D.coupling ⟨t, h⟩ :=
      dite_eq_left h
    rw [hc]
    exact D.isCoupling _
  · rw [show insertPointCoupling C t₀ hAB ht₀B hI hsub D hBA t = _ from dite_eq_right h]
    exact Measure.isCoupling_prod _ _

/-- **The comparison of journal Lemma 5.8.** From an actual comparison of radius `r` retaining
`J` in the original correspondence, an actual comparison of the same radius retaining
`insert t₀ J` in the modified correspondence. Its exceptional set is the original one with `t₀`
removed, and its coupling at every original nonexceptional time is the original coupling. -/
def AdmissibleComparison.insertPoint (D : C.AdmissibleComparison i j μ ν J r)
    (hBA : B ⊆ insert t₀ A) :
    (C.insertPoint t₀ hAB ht₀B hI hsub).AdmissibleComparison i j μ ν (insert t₀ J) r where
  positive := D.positive
  exceptional := D.exceptional \ {t₀}
  measurable_exceptional :=
    D.measurable_exceptional.diff (measurableSet_singleton t₀).nullMeasurableSet
  exceptional_subset := sdiff_subset.trans (D.exceptional_subset.trans hAB)
  retained := insert_subset ⟨ht₀B, fun h => h.2 rfl⟩
    (fun _ ht => ⟨hAB (D.retained ht).1, fun h => (D.retained ht).2 h.1⟩)
  defined := insertPoint_defined C t₀ hAB ht₀B hI hsub hBA D.defined
  coupling := insertPointCoupling C t₀ hAB ht₀B hI hsub D hBA
  isCoupling := insertPointCoupling_isCoupling C t₀ hAB ht₀B hI hsub D hBA
  volume_le := (measure_mono sdiff_subset).trans D.volume_le
  kernel_cost_le s t hst := by
    by_cases hs₀ : (s : ℝ) = t₀
    · refine (lintegral_congr fun p =>
        insertPoint_kernelTransportCost_of_eq C t₀ hAB ht₀B hI hsub i j _ _ hst hs₀ p).trans_le ?_
      rw [lintegral_zero]
      exact zero_le
    have hs : (s : ℝ) ∈ A \ D.exceptional :=
      ⟨(hBA s.2.1).resolve_left hs₀, fun hE => s.2.2 ⟨hE, hs₀⟩⟩
    by_cases ht₀ : (t : ℝ) = t₀
    · have hq := (insertPointCoupling_isCoupling C t₀ hAB ht₀B hI hsub D hBA
        t).isProbabilityMeasure
      calc _ ≤ ∫⁻ _, ENNReal.ofReal r ∂insertPointCoupling C t₀ hAB ht₀B hI hsub D hBA t :=
            lintegral_mono fun p =>
              insertPoint_kernelTransportCost_le C t₀ hAB ht₀B hI hsub D _ _ hst hs hs₀ ht₀ p
        _ = ENNReal.ofReal r := by rw [lintegral_const, measure_univ, mul_one]
    · have ht : (t : ℝ) ∈ A \ D.exceptional :=
        ⟨(hBA t.2.1).resolve_left ht₀, fun hE => t.2.2 ⟨hE, ht₀⟩⟩
      have hc : insertPointCoupling C t₀ hAB ht₀B hI hsub D hBA t = D.coupling ⟨t, ht⟩ :=
        dite_eq_left ht
      rw [hc]
      exact (lintegral_congr fun p => insertPoint_kernelTransportCost_of_ne C t₀ hAB ht₀B hI hsub
        i j _ _ hst hs₀ ht₀ p).trans_le (D.kernel_cost_le ⟨s, hs⟩ ⟨t, ht⟩ hst)

/-- The modified comparison has exactly the original exceptional set with `t₀` removed. -/
@[simp] theorem AdmissibleComparison.insertPoint_exceptional
    (D : C.AdmissibleComparison i j μ ν J r) (hBA : B ⊆ insert t₀ A) :
    (D.insertPoint C t₀ hAB ht₀B hI hsub hBA).exceptional = D.exceptional \ {t₀} := rfl

/-- At every original nonexceptional time the modified comparison keeps the original coupling. -/
theorem AdmissibleComparison.insertPoint_coupling (D : C.AdmissibleComparison i j μ ν J r)
    (hBA : B ⊆ insert t₀ A) (t : (B \ (D.exceptional \ {t₀}) : Set ℝ))
    (ht : (t : ℝ) ∈ A \ D.exceptional) :
    (D.insertPoint C t₀ hAB ht₀B hI hsub hBA).coupling t = D.coupling ⟨t, ht⟩ := by
  exact dite_eq_left ht

/-- The source inequality of journal Lemma 5.8: the modified correspondence, retaining `t₀` in
addition, has within-correspondence distance at most that of the original correspondence. -/
theorem fDistanceWithin_insertPoint_le (hBA : B ⊆ insert t₀ A) :
    (C.insertPoint t₀ hAB ht₀B hI hsub).fDistanceWithin i j μ ν (insert t₀ J) ≤
      C.fDistanceWithin i j μ ν J :=
  le_fDistanceWithin fun _ D => fDistanceWithin_le_of_comparison (D.insertPoint C t₀ hAB ht₀B hI
    hsub hBA)

end Correspondence

end Bamler.MetricFlow

namespace Bamler.MetricFlowPair

open MetricFlow MetricFlow.Correspondence

variable {I : Set ℝ}

section Binary

variable {P Q : MetricFlowPair.{u} I} {t₀ : ℝ}

/-- Both members of a binary family with singleton slices at `t₀` are defined at `t₀`. -/
theorem binaryFamily_mem_times (hP : P.HasSingletonSlice t₀) (hQ : Q.HasSingletonSlice t₀) :
    ∀ b, t₀ ∈ (binaryFamily P Q b).times
  | false => hP.fst
  | true => hQ.fst

/-- Both members of a binary family with singleton slices at `t₀` have singleton slices
there. -/
theorem binaryFamily_subsingleton (hP : P.HasSingletonSlice t₀) (hQ : Q.HasSingletonSlice t₀) :
    ∀ b, Subsingleton ((binaryFamily P Q b).flow.Slice ⟨t₀, binaryFamily_mem_times hP hQ b⟩)
  | false => hP.snd
  | true => hQ.snd

variable {W : Set ℝ}

/-- A binary correspondence of two restrictions, read as a correspondence of the original flows
over the same ambient window. All data are unchanged. -/
def ofRestrictBinary (h : W ⊆ I) (C : BinaryCorrespondence.{u, v} (P.restrict h) (Q.restrict h)) :
    Correspondence.{u, v} (fun b => (binaryFamily P Q b).flow) W where
  Space := C.Space
  metric := C.metric
  times := C.times
  subset_domain b := by cases b <;> exact fun _ ht => (C.subset_domain _ ht).2
  subset_ambient := C.subset_ambient
  embedding b := by cases b <;> exact C.embedding _
  isometry_embedding b := by cases b <;> exact C.isometry_embedding _

/-- An actual comparison of two restrictions, read in the correspondence of the original flows,
with all data unchanged. -/
def ofRestrictBinaryComparison (h : W ⊆ I)
    {C : BinaryCorrespondence.{u, v} (P.restrict h) (Q.restrict h)} {K : Set ℝ} {r : ℝ}
    (D : C.AdmissibleComparison false true (P.restrict h).conjugate (Q.restrict h).conjugate K r) :
    (ofRestrictBinary h C).AdmissibleComparison false true P.conjugate Q.conjugate K r :=
  ⟨D.positive, D.exceptional, D.measurable_exceptional, D.exceptional_subset, D.retained,
    D.defined, D.coupling, D.isCoupling, D.volume_le, D.kernel_cost_le⟩

/-- A correspondence of the original flows over an ambient window, read as a binary
correspondence of the two restrictions to that window. All data are unchanged. -/
def toRestrictBinary (h : W ⊆ I)
    (C : Correspondence.{u, v} (fun b => (binaryFamily P Q b).flow) W) :
    BinaryCorrespondence.{u, v} (P.restrict h) (Q.restrict h) where
  Space := C.Space
  metric := C.metric
  times := C.times
  subset_domain b := by
    cases b <;> exact fun _ ht => ⟨C.subset_ambient _ ht, C.subset_domain _ ht⟩
  subset_ambient := C.subset_ambient
  embedding b := by cases b <;> exact C.embedding _
  isometry_embedding b := by cases b <;> exact C.isometry_embedding _

/-- An actual comparison of the original flows over an ambient window, read in the binary
correspondence of the two restrictions, with all data unchanged. -/
def toRestrictBinaryComparison (h : W ⊆ I)
    {C : Correspondence.{u, v} (fun b => (binaryFamily P Q b).flow) W} {K : Set ℝ} {r : ℝ}
    (D : C.AdmissibleComparison false true P.conjugate Q.conjugate K r) :
    (toRestrictBinary h C).AdmissibleComparison false true (P.restrict h).conjugate
      (Q.restrict h).conjugate K r :=
  ⟨D.positive, D.exceptional, D.measurable_exceptional, D.exceptional_subset, D.retained,
    D.defined, D.coupling, D.isCoupling, D.volume_le, D.kernel_cost_le⟩

end Binary

variable {t₀ : ℝ}

/-- **Journal Lemma 5.8, first claim.** If two metric flow pairs have singleton slices at `t₀`,
then retaining `t₀` in addition does not change their intrinsic F-distance:
`d_F^{insert t₀ J} = d_F^J`. The source takes `t₀ = max I`; maximality is not needed. -/
theorem fDistance_insert_of_hasSingletonSlice (P Q : MetricFlowPair.{u} I)
    (hP : P.HasSingletonSlice t₀) (hQ : Q.HasSingletonSlice t₀) (J : Set ℝ) :
    fDistance P Q (insert t₀ J) = fDistance P Q J := by
  apply le_antisymm _ (fDistance_mono_retained P Q (subset_insert t₀ J))
  refine le_fDistance P Q J fun C _ => le_fDistanceWithin fun r D => ?_
  exact fDistance_le_of_comparison P Q (insert t₀ J)
    (C.insertPoint t₀ subset_rfl (P.subset hP.fst) (binaryFamily_mem_times hP hQ)
      (binaryFamily_subsingleton hP hQ))
    (D.insertPoint C t₀ subset_rfl (P.subset hP.fst) (binaryFamily_mem_times hP hQ)
      (binaryFamily_subsingleton hP hQ) (subset_insert t₀ I))

/-- Journal Lemma 5.8 in the source notation `J ∪ {t_max}`. -/
theorem fDistance_union_singleton_of_hasSingletonSlice (P Q : MetricFlowPair.{u} I)
    (hP : P.HasSingletonSlice t₀) (hQ : Q.HasSingletonSlice t₀) (J : Set ℝ) :
    fDistance P Q (J ∪ {t₀}) = fDistance P Q J := by
  rw [union_singleton]
  exact fDistance_insert_of_hasSingletonSlice P Q hP hQ J

/-- **Journal Lemma 5.8, "in particular".** `d_F^{t₀} = d_F` for pairs with singleton slices
at `t₀`. -/
theorem fDistance_singleton_of_hasSingletonSlice (P Q : MetricFlowPair.{u} I)
    (hP : P.HasSingletonSlice t₀) (hQ : Q.HasSingletonSlice t₀) :
    fDistance P Q {t₀} = fDistance P Q ∅ := by
  rw [← insert_empty_eq]
  exact fDistance_insert_of_hasSingletonSlice P Q hP hQ ∅

/-- Removing a time from the ambient domain, and from the retained set, cannot increase the
intrinsic F-distance. No singleton hypothesis is needed. The proof restricts every actual
correspondence and comparison to the window `ℝ \ {t₀}`, with the original couplings. -/
theorem fDistance_restrict_diff_singleton_le (P Q : MetricFlowPair.{u} I) (t₀ : ℝ)
    (J : Set ℝ) :
    fDistance (P.restrict (sdiff_subset : I \ {t₀} ⊆ I)) (Q.restrict sdiff_subset) (J \ {t₀}) ≤
      fDistance P Q J := by
  refine le_fDistance P Q J fun C _ => le_fDistanceWithin fun r D => ?_
  exact fDistance_le_of_comparison _ _ _
    (toRestrictBinary sdiff_subset (C.restrictTime (inter_subset_left : I ∩ {t₀}ᶜ ⊆ I)))
    (toRestrictBinaryComparison sdiff_subset
      (D.restrictWindow (measurableSet_singleton t₀).compl))

/-- **Journal Lemma 5.8, last claim (terminal removal).** For pairs with singleton slices at
`t₀`, retaining `t₀` gives the intrinsic distance of the restrictions to `I \ {t₀}`, retaining
the rest of `J`. -/
theorem fDistance_insert_eq_restrict (P Q : MetricFlowPair.{u} I)
    (hP : P.HasSingletonSlice t₀) (hQ : Q.HasSingletonSlice t₀) (J : Set ℝ) :
    fDistance P Q (insert t₀ J) =
      fDistance (P.restrict (sdiff_subset : I \ {t₀} ⊆ I)) (Q.restrict sdiff_subset)
        (J \ {t₀}) := by
  apply le_antisymm
  · refine le_fDistance _ _ _ fun C₀ _ => le_fDistanceWithin fun r D₀ => ?_
    have hBA : I ⊆ insert t₀ (I \ {t₀}) := fun t ht => by
      by_cases h : t = t₀
      · exact Or.inl h
      · exact Or.inr ⟨ht, h⟩
    have hJ : insert t₀ J ⊆ insert t₀ (J \ {t₀}) := fun t ht => by
      rcases ht with h | h
      · exact Or.inl h
      · by_cases h' : t = t₀
        · exact Or.inl h'
        · exact Or.inr ⟨h, h'⟩
    exact fDistance_le_of_comparison P Q (insert t₀ J)
      ((ofRestrictBinary sdiff_subset C₀).insertPoint t₀ sdiff_subset (P.subset hP.fst)
        (binaryFamily_mem_times hP hQ) (binaryFamily_subsingleton hP hQ))
      (((ofRestrictBinaryComparison sdiff_subset D₀).insertPoint (ofRestrictBinary sdiff_subset C₀)
        t₀ sdiff_subset (P.subset hP.fst) (binaryFamily_mem_times hP hQ)
        (binaryFamily_subsingleton hP hQ) hBA).monoRetained hJ)
  · have h := fDistance_restrict_diff_singleton_le P Q t₀ (insert t₀ J)
    rwa [insert_sdiff_of_mem J (mem_singleton t₀)] at h

/-- Journal Lemma 5.8 combined: for pairs with singleton slices at `t₀`, the intrinsic distance
retaining `J` equals the intrinsic distance of the restrictions to `I \ {t₀}` retaining
`J \ {t₀}`. -/
theorem fDistance_eq_restrict_of_hasSingletonSlice (P Q : MetricFlowPair.{u} I)
    (hP : P.HasSingletonSlice t₀) (hQ : Q.HasSingletonSlice t₀) (J : Set ℝ) :
    fDistance P Q J =
      fDistance (P.restrict (sdiff_subset : I \ {t₀} ⊆ I)) (Q.restrict sdiff_subset)
        (J \ {t₀}) := by
  rw [← fDistance_insert_of_hasSingletonSlice P Q hP hQ J, fDistance_insert_eq_restrict P Q hP hQ]

/-- **Journal Lemma 5.8, displayed identity.** For pairs with singleton slices at `t₀`,
`d_F^{t₀}(X¹, X²) = d_F(X¹_{I \ {t₀}}, X²_{I \ {t₀}})`. -/
theorem fDistance_singleton_eq_restrict (P Q : MetricFlowPair.{u} I)
    (hP : P.HasSingletonSlice t₀) (hQ : Q.HasSingletonSlice t₀) :
    fDistance P Q {t₀} =
      fDistance (P.restrict (sdiff_subset : I \ {t₀} ⊆ I)) (Q.restrict sdiff_subset) ∅ := by
  have h := fDistance_insert_eq_restrict P Q hP hQ ∅
  rwa [insert_empty_eq, empty_sdiff] at h

end Bamler.MetricFlowPair
