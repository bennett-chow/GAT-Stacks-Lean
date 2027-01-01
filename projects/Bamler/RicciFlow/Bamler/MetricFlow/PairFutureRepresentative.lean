/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateFutureCompletion
import RicciFlow.Bamler.MetricFlow.CompletionExistence
import RicciFlow.Bamler.MetricFlow.PairQuotient
import RicciFlow.MeasureTheory.Measure.ConullRightLimitClosure
/-! # Actual fully defined representatives in journal Remark 7.2 -/
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
open MetricFlow
universe u
variable {I A J : Set ℝ}
/-- Restrict an actual future completion and its extended distinguished
probabilities to a prescribed conull domain inside the original ambient interval. -/
noncomputable def futureCompletionPair (P : MetricFlowPair.{u} I)
    (C : FutureCompletion P.flow) (hAI : A ⊆ I)
    (hAC : A ⊆ rightLimitClosure P.times) (hnull : volume (I \ A) = 0) :
    MetricFlowPair.{u} I where
  times := A
  subset := hAI
  null_compl := hnull
  flow := C.flow.restrict hAC
  conjugate := (C.extendConjugate P.conjugate).restrict C.flow hAC
  fullSupport t := C.extendConjugate_fullSupport P.conjugate P.fullSupport ⟨t,hAC t.2⟩
/-- The actual original embedding on the common times gives a
measure-preserving almost-always isometry, retaining every common time and kernel. -/
noncomputable def futureCompletionPairIsometry (P : MetricFlowPair.{u} I)
    (C : FutureCompletion P.flow) (hAI : A ⊆ I)
    (hAC : A ⊆ rightLimitClosure P.times) (hnull : volume (I \ A) = 0) :
    P.AEIsometry (P.futureCompletionPair C hAI hAC hnull) where
  times := P.times ∩ A
  subset_left := inter_subset_left
  subset_right := inter_subset_right
  null_left := by
    apply measure_mono_null (t := I \ A) _ hnull
    intro t ht
    exact ⟨P.subset ht.1, fun h => ht.2 ⟨ht.1,h⟩⟩
  null_right := by
    apply measure_mono_null (t := I \ P.times) _ P.null_compl
    intro t ht
    exact ⟨hAI ht.1, fun h => ht.2 ⟨h,ht.1⟩⟩
  iso := {
    slice := fun t => C.embedding.slice ⟨t,t.2.1⟩
    map_kernel := fun s t hst x => C.embedding.map_kernel ⟨s,s.2.1⟩ ⟨t,t.2.1⟩ hst x }
  map_probability t := (C.extendConjugate_probability_old P.conjugate ⟨t,t.2.1⟩).symm

/-- An H-concentrated pair has an equivalent representative on ANY
prescribed conull subset of its right-limit closure, retaining J and the SAME H. -/
theorem exists_full_representative_on_rightLimit_subset
    (P : MetricFlowPair.{u} I) {H : NNReal} (hH : P.flow.IsHConcentrated H)
    (hAI : A ⊆ I) (hAC : A ⊆ rightLimitClosure P.times)
    (hnull : volume (I \ A) = 0) (hJ : P.IsFullyDefinedOn J) (hJA : J ⊆ A) :
    ∃ Q : MetricFlowPair.{u} I, Q.times = A ∧ Q.flow.IsHConcentrated H ∧
      P.IsAEIsometricOn Q J := by
  obtain ⟨C,hC,_⟩ := P.flow.exists_futureCompletion hH
  let Q := P.futureCompletionPair C hAI hAC hnull
  refine ⟨Q,rfl,?_,P.futureCompletionPairIsometry C hAI hAC hnull,?_⟩
  · intro s t hst x y
    exact hC ▸ C.concentrated ⟨s,hAC s.2⟩ ⟨t,hAC t.2⟩ hst x y
  · exact fun t ht => ⟨hJ ht,hJA ht⟩

open Classical in
/-- Journal Remark7.2: an H-concentrated pair on an interval bounded
above, fully defined on J, has an equivalent H-concentrated representative
whose EXACT time set is I when the supremum lies in J, and I minus the
supremum otherwise. The actual isometry preserves J, probabilities and kernels. -/
theorem exists_remark_7_2_representative
    (P : MetricFlowPair.{u} I) {H : NNReal} (hH : P.flow.IsHConcentrated H)
    (hI : OrdConnected I) (hbounded : BddAbove I) (hJ : P.IsFullyDefinedOn J) :
    ∃ Q : MetricFlowPair.{u} I,
      Q.times = (if sSup I ∈ J then I else I \ {sSup I}) ∧
      Q.flow.IsHConcentrated H ∧ P.IsAEIsometricOn Q J := by
  classical
  by_cases hT : sSup I ∈ J
  · simp only [ite_eq_left hT]
    exact P.exists_full_representative_on_rightLimit_subset hH Subset.rfl
      (hI.subset_rightLimitClosure_of_conull_of_top_mem hbounded P.null_compl (hJ hT))
      (by simp) hJ (hJ.trans P.subset)
  · simp only [ite_eq_right hT]
    apply P.exists_full_representative_on_rightLimit_subset hH sdiff_subset
      (hI.sdiff_top_subset_rightLimitClosure_of_conull hbounded P.null_compl)
      (measure_mono_null (by intro t ht; by_contra hn; exact ht.2 ⟨ht.1,hn⟩)
        (measure_singleton (sSup I))) hJ
    exact fun t ht => ⟨P.subset (hJ ht), fun he => hT (he ▸ ht)⟩
end Bamler.MetricFlowPair
