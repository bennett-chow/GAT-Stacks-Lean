/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairIntrinsicDistance
import RicciFlow.Bamler.MetricFlow.CorrespondenceSymmetry
/-! # Symmetry of intrinsic F-distance
Reverse the actual ordered pair and use the original swapped comparison
couplings. No intrinsic triangle inequality or quotient identification is used.
-/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
universe u v
noncomputable section
namespace Bamler.MetricFlowPair
variable {I : Set ℝ} {P Q : MetricFlowPair.{u} I}
/-- Reverse the ordered pair in a binary correspondence, retaining the actual ambient fibers. -/
def BinaryCorrespondence.swap (C : BinaryCorrespondence.{u, v} P Q) :
    BinaryCorrespondence.{u, v} Q P where
  Space := C.Space
  metric := C.metric
  times b := C.times (!b)
  subset_domain b := by cases b <;> exact C.subset_domain _
  subset_ambient b := C.subset_ambient (!b)
  embedding b := by cases b <;> exact C.embedding _
  isometry_embedding b := by cases b <;> exact C.isometry_embedding _
/-- Reversal keeps exactly the original domain at the reversed index. -/
@[simp] theorem BinaryCorrespondence.swap_times (C : BinaryCorrespondence.{u, v} P Q) (b : Bool) :
    C.swap.times b = C.times (!b) := rfl
/-- The first reversed embedding is the actual original second embedding. -/
@[simp] theorem BinaryCorrespondence.swap_embedding_false
    (C : BinaryCorrespondence.{u, v} P Q) (t : C.times true) :
    C.swap.embedding false t = C.embedding true t := rfl
/-- The second reversed embedding is the actual original first embedding. -/
@[simp] theorem BinaryCorrespondence.swap_embedding_true
    (C : BinaryCorrespondence.{u, v} P Q) (t : C.times false) :
    C.swap.embedding true t = C.embedding false t := rfl

/-- Reverse an actual binary comparison using the original swapped coupling family. -/
def BinaryCorrespondence.swapComparison (C : BinaryCorrespondence.{u, v} P Q)
    {J : Set ℝ} {r : ℝ}
    (B : C.AdmissibleComparison false true P.conjugate Q.conjugate J r) :
    C.swap.AdmissibleComparison false true Q.conjugate P.conjugate J r :=
  ⟨B.symm.positive, B.symm.exceptional, B.symm.measurable_exceptional,
    B.symm.exceptional_subset, B.symm.retained, B.symm.defined,
    B.symm.coupling, B.symm.isCoupling, B.symm.volume_le, B.symm.kernel_cost_le⟩
/-- Binary reversal retains exactly the original exceptional set. -/
@[simp] theorem BinaryCorrespondence.swapComparison_exceptional
    (C : BinaryCorrespondence.{u, v} P Q) {J : Set ℝ} {r : ℝ}
    (B : C.AdmissibleComparison false true P.conjugate Q.conjugate J r) :
    (C.swapComparison B).exceptional = B.exceptional := rfl
/-- Binary reversal uses the actual swapped original coupling at every retained time. -/
@[simp] theorem BinaryCorrespondence.swapComparison_coupling
    (C : BinaryCorrespondence.{u, v} P Q) {J : Set ℝ} {r : ℝ}
    (B : C.AdmissibleComparison false true P.conjugate Q.conjugate J r)
    (t : (I \ B.exceptional : Set ℝ)) :
    (C.swapComparison B).coupling t = (B.coupling t).map Prod.swap := rfl

/-- The extended intrinsic distance between actual metric flow pairs is symmetric. -/
theorem fDistance_comm (P Q : MetricFlowPair.{u} I) (J : Set ℝ) :
    fDistance P Q J = fDistance Q P J := by
  apply le_antisymm
  · apply le_fDistance
    intro C _hC
    exact MetricFlow.Correspondence.le_fDistanceWithin (fun _ B =>
      fDistance_le_of_comparison P Q J C.swap (C.swapComparison B))
  · apply le_fDistance
    intro C _hC
    exact MetricFlow.Correspondence.le_fDistanceWithin (fun _ B =>
      fDistance_le_of_comparison Q P J C.swap (C.swapComparison B))
end Bamler.MetricFlowPair
