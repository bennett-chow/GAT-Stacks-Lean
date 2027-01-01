/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceStarGluing
import RicciFlow.Bamler.MetricFlow.CorrespondenceExtendIndex
import RicciFlow.Bamler.MetricFlow.PairIntrinsicDistance
import RicciFlow.Bamler.MetricFlow.ComparisonReindex
/-! # One full-domain correspondence for an arbitrary binary star family -/
open Set Function TopologicalSpace MeasureTheory Filter
open scoped ENNReal Topology
namespace Bamler.MetricFlowPair
open MetricFlow.Correspondence
universe u v
variable {A : Set ℝ}

/-- A sequence of actual metric flow pairs together with its given limit
pair, indexed by Option natural numbers. -/
def sequenceFamily (P : ℕ → MetricFlowPair.{u} A) (Q : MetricFlowPair.{u} A) :
    Option ℕ → MetricFlowPair.{u} A | some n => P n | none => Q

private def starCorrespondence (P : ℕ → MetricFlowPair.{u} A) (Q : MetricFlowPair.{u} A)
    (n : ℕ) (C : BinaryCorrespondence.{u, v} (P n) Q) :
    MetricFlow.Correspondence.{u, v} (fun b => (sequenceFamily P Q (starIndex n b)).flow) A where
  Space := C.Space
  metric := C.metric
  times := C.times
  subset_domain b := by cases b <;> exact C.subset_domain _
  subset_ambient := C.subset_ambient
  embedding b := by cases b <;> exact C.embedding _
  isometry_embedding b := by cases b <;> exact C.isometry_embedding _

private def starComparison (P : ℕ → MetricFlowPair.{u} A) (Q : MetricFlowPair.{u} A)
    (n : ℕ) (C : BinaryCorrespondence.{u, v} (P n) Q) {J : Set ℝ} {r : ℝ}
    (B : C.AdmissibleComparison false true (P n).conjugate Q.conjugate J r) :
    (starCorrespondence P Q n C).AdmissibleComparison false true
      (P n).conjugate Q.conjugate J r :=
  ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
    B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩

/-- Given arbitrary actual binary correspondences to one fixed pair,
construct ONE source-universe correspondence with complete separable ambients,
ALL actual time domains of every original pair and the given fixed pair, and
no larger within-distance for ANY retained set at any old index. Construct
exact binary models, extend missing old embeddings, then perform actual star
gluing. Every comparison transports with its original coupling measures. -/
theorem exists_complete_full_correspondence_of_star_family
    (P : ℕ → MetricFlowPair.{u} A) (Q : MetricFlowPair.{u} A)
    (C : ∀ n, BinaryCorrespondence.{u, v} (P n) Q) :
    ∃ D : MetricFlow.Correspondence.{u, u} (fun o => (sequenceFamily P Q o).flow) A,
      (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, SeparableSpace (D.Space t)) ∧
      (∀ n, D.times (some n) = (P n).times) ∧ D.times none = Q.times ∧
      ∀ n (J : Set ℝ), D.fDistanceWithin (some n) none (P n).conjugate Q.conjugate J ≤
        (C n).fDistanceWithin false true (P n).conjugate Q.conjugate J := by
  classical
  choose C' ht hc hs ha using fun n => (C n).exists_binary_model
  let a n := Classical.choice (ha n)
  let : ∀ n t, SeparableSpace ((C' n).Space t) := hs
  choose E hec hes het heother hae using
    fun n => (C' n).exists_complete_separable_extend_index false
  let ae n := Classical.choice (hae n)
  let S n := starCorrespondence P Q n (E n)
  let : ∀ n t, SeparableSpace ((S n).Space t) := fun n t => hes n t
  obtain ⟨D, hD, hDs, htimes, hnone, ⟨e⟩⟩ :=
    exists_complete_separable_star_gluing (F := fun o => (sequenceFamily P Q o).flow) S
  refine ⟨D, hD, hDs, fun n => (htimes n).trans ((het n).trans (inter_eq_left.mpr (P n).subset)),
    hnone.trans (inter_eq_left.mpr Q.subset), ?_⟩
  intro n J
  apply le_fDistanceWithin
  intro r B
  let B' := (starComparison P Q n (E n) ((B.comapAmbient (a n)
    (fun b => by rw [ht n b])).mapAmbient (ae n))).mapAmbient (e n)
  exact MetricFlow.Correspondence.fDistanceWithin_le_of_comparison (B'.ofReindex (starIndex n))
end Bamler.MetricFlowPair
