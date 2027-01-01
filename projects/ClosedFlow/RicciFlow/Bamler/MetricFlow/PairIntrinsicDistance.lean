/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairDistanceWithin
import RicciFlow.Bamler.MetricFlow.CorrespondenceBinaryModel
import RicciFlow.Bamler.MetricFlow.ComparisonAmbient
/-! # Intrinsic F-distance between metric flow pairs
Journal Definition 5.7, before quotient descent. The infimum is over actual
binary correspondences fully defined on the retained set. Whole-correspondence
reduction proves that the source universe suffices for arbitrary ambient
universes, with the original exceptional sets and coupling families unchanged.
-/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
universe u v
noncomputable section
namespace Bamler.MetricFlowPair
variable {I : Set ℝ}
/-- The actual ordered pair of metric flow pairs, indexed by Bool. -/
def binaryFamily (P Q : MetricFlowPair.{u} I) : Bool → MetricFlowPair.{u} I
  | false => P
  | true => Q
/-- The first entry is the supplied first pair. -/
@[simp] theorem binaryFamily_false (P Q : MetricFlowPair.{u} I) : binaryFamily P Q false = P := rfl
/-- The second entry is the supplied second pair. -/
@[simp] theorem binaryFamily_true (P Q : MetricFlowPair.{u} I) : binaryFamily P Q true = Q := rfl
/-- An actual binary correspondence over the common ambient time set. -/
abbrev BinaryCorrespondence (P Q : MetricFlowPair.{u} I) :=
  MetricFlow.Correspondence.{u, v} (fun b => (binaryFamily P Q b).flow) I

/-- The extended intrinsic F-distance, as the infimum over actual correspondences
retaining J (journal Definition5.7). The ambient carriers lie in the source universe. -/
def fDistance (P Q : MetricFlowPair.{u} I) (J : Set ℝ) : ℝ≥0∞ :=
  ⨅ (C : BinaryCorrespondence.{u, u} P Q) (_ : C.IsFullyDefinedOn J),
    fDistanceWithin (binaryFamily P Q) C false true J

/-- Each source-universe correspondence retaining J bounds the intrinsic distance. -/
theorem fDistance_le_within (P Q : MetricFlowPair.{u} I) (J : Set ℝ)
    (C : BinaryCorrespondence.{u, u} P Q) (hC : C.IsFullyDefinedOn J) :
    fDistance P Q J ≤ fDistanceWithin (binaryFamily P Q) C false true J :=
  iInf_le_of_le C (iInf_le _ hC)

/-- A lower bound for every actual correspondence bounds the intrinsic infimum. -/
theorem le_fDistance (P Q : MetricFlowPair.{u} I) (J : Set ℝ) {a : ℝ≥0∞}
    (h : ∀ (C : BinaryCorrespondence.{u, u} P Q), C.IsFullyDefinedOn J →
      a ≤ fDistanceWithin (binaryFamily P Q) C false true J) :
    a ≤ fDistance P Q J := le_iInf (fun C => le_iInf (h C))

/-- An intrinsic strict upper threshold is witnessed by an actual correspondence. -/
theorem fDistance_lt_iff (P Q : MetricFlowPair.{u} I) (J : Set ℝ) {a : ℝ≥0∞} :
    fDistance P Q J < a ↔ ∃ (C : BinaryCorrespondence.{u, u} P Q), C.IsFullyDefinedOn J ∧
      fDistanceWithin (binaryFamily P Q) C false true J < a := by
  simp only [fDistance, iInf_lt_iff]
  exact exists_congr (fun _ => exists_prop)

/-- Retaining fewer designated times cannot increase intrinsic distance. -/
theorem fDistance_mono_retained (P Q : MetricFlowPair.{u} I) {J K : Set ℝ} (hKJ : K ⊆ J) :
    fDistance P Q K ≤ fDistance P Q J := by
  apply le_fDistance
  intro C hC
  exact (fDistance_le_within P Q K C (hC.mono hKJ)).trans
    (MetricFlow.Correspondence.fDistanceWithin_mono_retained hKJ)
/-- Any actual correspondence retaining J bounds the intrinsic distance, regardless
of ambient universe. Whole-correspondence reduction retains all times and costs. -/
theorem fDistance_le_within_any_universe (P Q : MetricFlowPair.{u} I) (J : Set ℝ)
    (C : BinaryCorrespondence.{u, v} P Q) (hC : C.IsFullyDefinedOn J) :
    fDistance P Q J ≤ fDistanceWithin (binaryFamily P Q) C false true J := by
  obtain ⟨D, ht, _hc, _hs, ⟨e⟩⟩ := C.exists_binary_model
  have hD : D.IsFullyDefinedOn J := fun b => (hC b).trans (ht b).symm.subset
  exact (fDistance_le_within P Q J D hD).trans_eq
    (e.fDistanceWithin_eq (fun b => (ht b).symm.subset)).symm

/-- Any actual comparison in any ambient universe bounds the intrinsic distance. -/
theorem fDistance_le_of_comparison (P Q : MetricFlowPair.{u} I) (J : Set ℝ)
    (C : BinaryCorrespondence.{u, v} P Q) {r : ℝ}
    (B : C.AdmissibleComparison false true P.conjugate Q.conjugate J r) :
    fDistance P Q J ≤ ENNReal.ofReal r := by
  have hC : C.IsFullyDefinedOn J := by
    intro b t ht
    cases b
    · exact (B.subset_commonTimes ht).1
    · exact (B.subset_commonTimes ht).2
  exact (fDistance_le_within_any_universe P Q J C hC).trans
    (MetricFlow.Correspondence.fDistanceWithin_le_of_comparison B)

/-- Every strict intrinsic upper threshold is realized by actual comparison data
at a positive radius below that threshold, and conversely. -/
theorem fDistance_lt_iff_comparison (P Q : MetricFlowPair.{u} I) (J : Set ℝ) {a : ℝ≥0∞} :
    fDistance P Q J < a ↔ ∃ (C : BinaryCorrespondence.{u, u} P Q) (r : ℝ),
      Nonempty (C.AdmissibleComparison false true P.conjugate Q.conjugate J r) ∧
        ENNReal.ofReal r < a := by
  constructor
  · intro h
    obtain ⟨C, _hC, hC⟩ := (fDistance_lt_iff P Q J).mp h
    obtain ⟨r, hr, hra⟩ := MetricFlow.Correspondence.fDistanceWithin_lt_iff.mp hC
    exact ⟨C, r, hr, hra⟩
  · rintro ⟨C, r, ⟨B⟩, hB⟩
    exact (fDistance_le_of_comparison P Q J C B).trans_lt hB

/-- Intrinsic distance is finite exactly when an actual comparison exists. -/
theorem fDistance_lt_top_iff (P Q : MetricFlowPair.{u} I) (J : Set ℝ) :
    fDistance P Q J < ⊤ ↔ ∃ (C : BinaryCorrespondence.{u, u} P Q) (r : ℝ),
      Nonempty (C.AdmissibleComparison false true P.conjugate Q.conjugate J r) := by
  simp only [fDistance_lt_iff_comparison, ENNReal.ofReal_lt_top, and_true]

/-- Intrinsic distance is infinite exactly when every actual comparison type is empty. -/
theorem fDistance_eq_top_iff (P Q : MetricFlowPair.{u} I) (J : Set ℝ) :
    fDistance P Q J = ⊤ ↔ ∀ (C : BinaryCorrespondence.{u, u} P Q) (r : ℝ),
      IsEmpty (C.AdmissibleComparison false true P.conjugate Q.conjugate J r) := by
  rw [← not_lt_top_iff, fDistance_lt_top_iff]
  simp only [not_exists, not_nonempty_iff]
end Bamler.MetricFlowPair
