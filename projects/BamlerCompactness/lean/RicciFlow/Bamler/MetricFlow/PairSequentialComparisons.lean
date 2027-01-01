/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceSequentialGluing
import RicciFlow.Bamler.MetricFlow.PairIntrinsicDistance
import RicciFlow.Bamler.MetricFlow.ComparisonReindex
/-! # One complete correspondence retaining every actual adjacent comparison -/
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
namespace Bamler.MetricFlowPair
open MetricFlow.Correspondence
universe u v
variable {A J : Set ℝ} (P : ℕ → MetricFlowPair.{u} A)

private def adjacentCorrespondence (n : ℕ) (C : BinaryCorrespondence.{u, v} (P n) (P (n + 1))) :
    MetricFlow.Correspondence.{u, v} (fun b => (P (adjacentIndex n b)).flow) A where
  Space := C.Space
  metric := C.metric
  times := C.times
  subset_domain b := by cases b <;> exact C.subset_domain _
  subset_ambient := C.subset_ambient
  embedding b := by cases b <;> exact C.embedding _
  isometry_embedding b := by cases b <;> exact C.isometry_embedding _

private def adjacentComparison (n : ℕ) (C : BinaryCorrespondence.{u, v} (P n) (P (n + 1)))
    {r : ℝ} (B : C.AdmissibleComparison false true (P n).conjugate (P (n + 1)).conjugate J r) :
    (adjacentCorrespondence P n C).AdmissibleComparison false true
      (P n).conjugate (P (n + 1)).conjugate J r :=
  ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
    B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩

/-- Place arbitrary actual adjacent binary comparisons in ONE complete
separable correspondence in the source universe. Every comparison retains its
radius, EXACT exceptional set and EXACT original coupling measures. The original
ambient spaces may have any universe and need not be complete or separable:
construct exact binary models before the countable gluing. -/
theorem exists_complete_correspondence_of_adjacent_comparisons
    (C : ∀ n, BinaryCorrespondence.{u, v} (P n) (P (n + 1))) {r : ℕ → ℝ}
    (B : ∀ n, (C n).AdmissibleComparison false true (P n).conjugate (P (n + 1)).conjugate J (r n)) :
    ∃ D : MetricFlow.Correspondence.{u, u} (fun n => (P n).flow) A,
      (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, SeparableSpace (D.Space t)) ∧
      ∃ B' : ∀ n, D.AdmissibleComparison n (n + 1) (P n).conjugate (P (n + 1)).conjugate J (r n),
        ∃ hE : ∀ n, (B' n).exceptional = (B n).exceptional,
          ∀ n (t : (A \ (B n).exceptional : Set ℝ)),
            (B' n).coupling ⟨t, by simpa only [hE n] using t.property⟩ = (B n).coupling t := by
  classical
  choose D htimes hcomplete hsep ha using fun n => (C n).exists_binary_model
  let a n := Classical.choice (ha n)
  let C' n := adjacentCorrespondence P n (D n)
  let : ∀ n t, SeparableSpace ((C' n).Space t) := fun n t => hsep n t
  obtain ⟨G, hGcomplete, hGsep, _, _, ⟨aG⟩⟩ :=
    exists_complete_separable_sequential_gluing (F := fun n => (P n).flow) C'
  let B' (n : ℕ) : G.AdmissibleComparison n (n + 1)
      (P n).conjugate (P (n + 1)).conjugate J (r n) :=
    ((adjacentComparison P n (D n) ((B n).comapAmbient (a n)
      (fun b => by rw [htimes n b]))).mapAmbient (aG n)).ofReindex (adjacentIndex n)
  exact ⟨G, hGcomplete, hGsep, B', fun _ => rfl, fun _ _ => rfl⟩
end Bamler.MetricFlowPair
