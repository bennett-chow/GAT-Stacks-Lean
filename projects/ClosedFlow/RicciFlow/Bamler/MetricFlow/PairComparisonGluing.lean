/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceGluing
import RicciFlow.Bamler.MetricFlow.PairIntrinsicDistance
import RicciFlow.Bamler.MetricFlow.ComparisonReindex
import RicciFlow.Bamler.MetricFlow.CorrespondenceTriangle
/-! # Combining comparisons in different ambient correspondences
Use full correspondence gluing, preserve the original data during ambient
transport and reindexing, then compose in one actual triple correspondence.
-/
open Set Bamler.MetricFlow.Correspondence
universe u v v'
noncomputable section
namespace Bamler.MetricFlowPair
variable {I : Set ℝ} (P Q R : MetricFlowPair.{u} I)
private def triple : Fin 3 → MetricFlowPair.{u} I :=
  Fin.cases P (Fin.cases Q (fun _ => R))
private def leftCorrespondence (C : BinaryCorrespondence.{u, v} P Q) :
    MetricFlow.Correspondence.{u, v} (fun b => (triple P Q R (leftPair b)).flow) I where
  Space := C.Space
  metric := C.metric
  times := C.times
  subset_domain b := by cases b <;> exact C.subset_domain _
  subset_ambient := C.subset_ambient
  embedding b := by cases b <;> exact C.embedding _
  isometry_embedding b := by cases b <;> exact C.isometry_embedding _
private def rightCorrespondence (C : BinaryCorrespondence.{u, v} Q R) :
    MetricFlow.Correspondence.{u, v} (fun b => (triple P Q R (rightPair b)).flow) I where
  Space := C.Space
  metric := C.metric
  times := C.times
  subset_domain b := by cases b <;> exact C.subset_domain _
  subset_ambient := C.subset_ambient
  embedding b := by cases b <;> exact C.embedding _
  isometry_embedding b := by cases b <;> exact C.isometry_embedding _
private def outerCorrespondence
    (C : MetricFlow.Correspondence.{u, v} (fun i => (triple P Q R i).flow) I) :
    BinaryCorrespondence.{u, v} P R where
  Space := C.Space
  metric := C.metric
  times b := C.times (outerPair b)
  subset_domain b := by cases b <;> exact C.subset_domain _
  subset_ambient b := C.subset_ambient (outerPair b)
  embedding b := by cases b <;> exact C.embedding _
  isometry_embedding b := by cases b <;> exact C.isometry_embedding _

variable {J : Set ℝ} {r : ℝ}
private def leftComparison (C : BinaryCorrespondence.{u, v} P Q)
    (B : C.AdmissibleComparison false true P.conjugate Q.conjugate J r) :
    (leftCorrespondence P Q R C).AdmissibleComparison false true P.conjugate Q.conjugate J r :=
  ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
    B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩
private def rightComparison (C : BinaryCorrespondence.{u, v} Q R)
    (B : C.AdmissibleComparison false true Q.conjugate R.conjugate J r) :
    (rightCorrespondence P Q R C).AdmissibleComparison false true Q.conjugate R.conjugate J r :=
  ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
    B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩
private def outerComparison
    (C : MetricFlow.Correspondence.{u, v} (fun i => (triple P Q R i).flow) I)
    (B : C.AdmissibleComparison 0 2 P.conjugate R.conjugate J r) :
    (outerCorrespondence P Q R C).AdmissibleComparison false true P.conjugate R.conjugate J r :=
  ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
    B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩

/-- Two actual binary comparisons yield an outer comparison at the sum radius.
Its exceptional set is exactly the union of the two original sets. The output
ambient universe is the maximum of the original ambient universes; the returned
comparison retains J and has one actual terminal coupling for all earlier times. -/
theorem exists_composite_comparison
    (C : BinaryCorrespondence.{u, v} P Q) (D : BinaryCorrespondence.{u, v'} Q R)
    {r₁ r₂ : ℝ} (B₁ : C.AdmissibleComparison false true P.conjugate Q.conjugate J r₁)
    (B₂ : D.AdmissibleComparison false true Q.conjugate R.conjugate J r₂) :
    ∃ (E : BinaryCorrespondence.{u, max v v'} P R)
      (B : E.AdmissibleComparison false true P.conjugate R.conjugate J (r₁ + r₂)),
      B.exceptional = B₁.exceptional ∪ B₂.exceptional := by
  let C' := leftCorrespondence P Q R C
  let D' := rightCorrespondence P Q R D
  obtain ⟨G, _h0, _h1, _h2, ⟨eL⟩, ⟨eR⟩⟩ := C'.exists_gluing (F := fun i => (triple P Q R i).flow) D'
  let T := G.restrictTime (show I ⊆ I ∪ I from subset_union_left)
  let BL := (leftComparison P Q R C B₁).mapAmbient eL
  let BR := (rightComparison P Q R D B₂).mapAmbient eR
  let L : T.AdmissibleComparison 0 1 P.conjugate Q.conjugate J r₁ :=
    AdmissibleComparison.ofReindex (C := T) (a := false) (b := true) leftPair BL
  let R' : T.AdmissibleComparison 1 2 Q.conjugate R.conjugate J r₂ :=
    AdmissibleComparison.ofReindex (C := T) (a := false) (b := true) rightPair BR
  exact ⟨outerCorrespondence P Q R T, outerComparison P Q R T (L.comp R'), rfl⟩
end Bamler.MetricFlowPair
