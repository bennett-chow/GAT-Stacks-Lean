/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowIsometryExtension
/-! # The exact qualified extension domain for a given flow isometry -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- The original times together with all common future-continuous full-support
right-limit times having a nonempty original future. This is the qualified
extension domain in journal Theorem4.17. -/
def isometryExtensionTimes
    {I J K : Set ℝ} (F : MetricFlow.{u} I) (P : MetricFlow.{u} J) (Q : MetricFlow.{u} K) : Set ℝ :=
  I ∪ {a | ∃ (haJ : a ∈ J) (haK : a ∈ K),
    a ∈ rightLimitClosure I ∧ P.IsFutureContinuousAt ⟨a, haJ⟩ ∧
      Q.IsFutureContinuousAt ⟨a, haK⟩ ∧ P.sliceSupport ⟨a, haJ⟩ = univ ∧
      Q.sliceSupport ⟨a, haK⟩ = univ ∧ ∃ T : I, a < (T : ℝ) ∧ Nonempty (F.Slice T)}

/-- The qualified extension domain lies in the first larger time set. -/
theorem isometryExtensionTimes_subset_left
    {I J K : Set ℝ} (F : MetricFlow.{u} I) (P : MetricFlow.{u} J) (Q : MetricFlow.{u} K)
    (hIJ : I ⊆ J) : isometryExtensionTimes F P Q ⊆ J := by
  rintro a (ha | ⟨haJ, _, _⟩)
  · exact hIJ ha
  · exact haJ

/-- The qualified extension domain lies in the second larger time set. -/
theorem isometryExtensionTimes_subset_right
    {I J K : Set ℝ} (F : MetricFlow.{u} I) (P : MetricFlow.{u} J) (Q : MetricFlow.{u} K)
    (hIK : I ⊆ K) : isometryExtensionTimes F P Q ⊆ K := by
  rintro a (ha | ⟨_, haK, _⟩)
  · exact hIK ha
  · exact haK

/-- Every time in the qualified extension domain is a right limit of old times. -/
theorem isometryExtensionTimes_subset_rightLimitClosure
    {I J K : Set ℝ} (F : MetricFlow.{u} I) (P : MetricFlow.{u} J) (Q : MetricFlow.{u} K) :
    isometryExtensionTimes F P Q ⊆ rightLimitClosure I := by
  rintro a (ha | ⟨_, _, ha, _⟩)
  · exact subset_rightLimitClosure I ha
  · exact ha

/-- Qualified journal Theorem4.17: the given original identifications extend
uniquely to the entire domain of common continuous full-support right limits
with a nonempty original future. All old point maps are retained exactly. -/
theorem existsUnique_flowIsometryOver_isometryExtensionTimes
    {I J K : Set ℝ} (F : MetricFlow.{u} I) (P : MetricFlow.{u} J)
    (Q : MetricFlow.{u} K) {HP HQ : ℝ≥0}
    (hP : P.IsHConcentrated HP) (hQ : Q.IsHConcentrated HQ)
    (hIJ : I ⊆ J) (hIK : I ⊆ K)
    (f : FlowIsometricEmbedding F P hIJ) (g : FlowIsometricEmbedding F Q hIK) :
    ∃! ψ : FlowIsometryOver P Q (isometryExtensionTimes_subset_left F P Q hIJ)
        (isometryExtensionTimes_subset_right F P Q hIK),
      ∀ (T : I) (w : F.Slice T), ψ.slice ⟨T, Or.inl T.property⟩ (f.slice T w) =
        g.slice T w := by
  have hprops (t : isometryExtensionTimes F P Q) (ht : (t : ℝ) ∉ I) :
      P.IsFutureContinuousAt ⟨t, isometryExtensionTimes_subset_left F P Q hIJ t.property⟩ ∧
      Q.IsFutureContinuousAt ⟨t, isometryExtensionTimes_subset_right F P Q hIK t.property⟩ ∧
      P.sliceSupport ⟨t, isometryExtensionTimes_subset_left F P Q hIJ t.property⟩ = univ ∧
      Q.sliceSupport ⟨t, isometryExtensionTimes_subset_right F P Q hIK t.property⟩ = univ ∧
      ∃ T : I, (t : ℝ) < T ∧ Nonempty (F.Slice T) := by
    obtain ha | ⟨_, _, _, h⟩ := t.property
    · exact (ht ha).elim
    · exact h
  exact existsUnique_flowIsometryOver_of_futureContinuous F P Q hP hQ
    (fun _ ht => Or.inl ht) (isometryExtensionTimes_subset_left F P Q hIJ)
    (isometryExtensionTimes_subset_right F P Q hIK)
    (isometryExtensionTimes_subset_rightLimitClosure F P Q) f g
    (fun t ht => (hprops t ht).1) (fun t ht => (hprops t ht).2.1)
    (fun t ht => (hprops t ht).2.2.1) (fun t ht => (hprops t ht).2.2.2.1)
    (fun t ht => (hprops t ht).2.2.2.2)
end Bamler.MetricFlow
namespace Bamler.MetricFlow.FlowIsometry
/-- A given old-domain flow isometry has exactly one extension to the qualified
domain of common future-continuous full-support right limits. -/
theorem existsUnique_extension
    {I J K : Set ℝ} (P : MetricFlow.{u} J) (Q : MetricFlow.{u} K)
    {HP HQ : ℝ≥0} (hP : P.IsHConcentrated HP) (hQ : Q.IsHConcentrated HQ)
    (hIJ : I ⊆ J) (hIK : I ⊆ K) (φ : FlowIsometryOver P Q hIJ hIK) :
    ∃! ψ : FlowIsometryOver P Q
        (isometryExtensionTimes_subset_left (P.restrict hIJ) P Q hIJ)
        (isometryExtensionTimes_subset_right (P.restrict hIJ) P Q hIK),
      ∀ (T : I) (x : P.Slice ⟨T, hIJ T.property⟩),
        ψ.slice ⟨T, Or.inl T.property⟩ x = φ.slice T x := by
  exact existsUnique_flowIsometryOver_isometryExtensionTimes (P.restrict hIJ) P Q
    hP hQ hIJ hIK (P.restrictFlowIsometricEmbedding hIJ) φ
end Bamler.MetricFlow.FlowIsometry
