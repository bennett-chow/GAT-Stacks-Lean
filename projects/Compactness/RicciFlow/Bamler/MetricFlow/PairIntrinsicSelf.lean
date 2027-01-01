/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairIntrinsicDistance
import RicciFlow.MeasureTheory.Measure.Coupling
/-! # Zero intrinsic distance of a metric-flow pair to itself
The correspondence uses the actual slice wherever the pair is defined and a
one-point ambient otherwise. Its exceptional set is exactly the missing times,
and its coupling at each available time is the actual diagonal measure.
-/
open MeasureTheory ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal
universe u
noncomputable section
namespace Bamler.MetricFlowPair
variable {I : Set ℝ}
private structure DiagonalFiber (P : MetricFlowPair.{u} I) (t : I) where
  Space : Type u
  metric : MetricSpace Space
  map : ∀ h : (t : ℝ) ∈ P.times, P.flow.Slice ⟨t, h⟩ → Space
  isometry_map : ∀ h, Isometry (map h)
private def diagonalData (P : MetricFlowPair.{u} I) (t : I) : DiagonalFiber P t := by
  classical
  by_cases ht : (t : ℝ) ∈ P.times
  · exact ⟨P.flow.Slice ⟨t, ht⟩, inferInstance, fun _ x => x, fun _ => isometry_id⟩
  · exact ⟨PUnit.{u + 1}, inferInstance, fun h => False.elim (ht h),
      fun h => False.elim (ht h)⟩
private def diagonalSpace (P : MetricFlowPair.{u} I) (t : I) : Type u :=
  (diagonalData P t).Space
private instance diagonalSpaceMetric (P : MetricFlowPair.{u} I) (t : I) :
    MetricSpace (diagonalSpace P t) := (diagonalData P t).metric
private instance diagonalSpaceMeasurable (P : MetricFlowPair.{u} I) (t : I) :
    MeasurableSpace (diagonalSpace P t) := borel _
private instance diagonalSpaceBorel (P : MetricFlowPair.{u} I) (t : I) :
    BorelSpace (diagonalSpace P t) := ⟨rfl⟩
private def diagonalMap (P : MetricFlowPair.{u} I) (t : P.times) (h : (t : ℝ) ∈ I) :
    P.flow.Slice t → diagonalSpace P ⟨t, h⟩ := (diagonalData P ⟨t, h⟩).map t.2
private theorem diagonalMap_isometry (P : MetricFlowPair.{u} I) (t : P.times)
    (h : (t : ℝ) ∈ I) : Isometry (diagonalMap P t h) :=
  (diagonalData P ⟨t, h⟩).isometry_map t.2

/-- The actual diagonal binary correspondence, on the whole pair time domain. -/
def BinaryCorrespondence.refl (P : MetricFlowPair.{u} I) :
    BinaryCorrespondence.{u, u} P P where
  Space := diagonalSpace P
  metric := inferInstance
  times _ := P.times
  subset_domain b := by cases b <;> exact Subset.rfl
  subset_ambient _ := P.subset
  embedding b := by cases b <;> exact fun t => diagonalMap P t (P.subset t.2)
  isometry_embedding b := by cases b <;> exact fun t => diagonalMap_isometry P t (P.subset t.2)

/-- Both diagonal embedding domains are exactly the pair domain. -/
@[simp] theorem BinaryCorrespondence.refl_times (P : MetricFlowPair.{u} I) (b : Bool) :
    (refl P).times b = P.times := rfl

/-- The two diagonal embeddings are the same actual map. -/
@[simp] theorem BinaryCorrespondence.refl_embedding_eq (P : MetricFlowPair.{u} I)
    (t : P.times) : (refl P).embedding false t = (refl P).embedding true t := rfl

private theorem refl_cost_diagonal (P : MetricFlowPair.{u} I)
    (s t : (BinaryCorrespondence.refl P).commonTimes false true) (hst : s ≤ t)
    (x : P.flow.Slice ⟨t, t.2.1⟩) :
    (BinaryCorrespondence.refl P).kernelTransportCost false true s t hst (x, x) = 0 := by
  let ρ := P.flow.kernelProbability ⟨s, s.2.1⟩ ⟨t, t.2.1⟩ hst x
  have h := wassersteinOnePrimal_map_eq_of_complete_source ρ ρ
    (diagonalMap_isometry P ⟨s, s.2.1⟩ (P.subset s.2.1))
  exact h.trans (wassersteinOnePrimal_self ρ)

/-- A comparison at every positive radius using the diagonal coupling.
It discards exactly the null set of missing pair times and retains all of J. -/
def BinaryCorrespondence.reflComparison (P : MetricFlowPair.{u} I) {J : Set ℝ}
    (hJ : P.IsFullyDefinedOn J) {r : ℝ} (hr : 0 < r) :
    (refl P).AdmissibleComparison false true P.conjugate P.conjugate J r := by
  let C := refl P
  have hd : I \ P.times ⊆ I := sdiff_subset
  have hg : I \ (I \ P.times) ⊆ P.times := fun t ht => by
    by_contra hn
    exact ht.2 ⟨ht.1, hn⟩
  refine {
    positive := hr
    exceptional := I \ P.times
    measurable_exceptional := NullMeasurableSet.of_null P.null_compl
    exceptional_subset := hd
    retained := fun t ht => ⟨P.subset (hJ ht), fun hn => hn.2 (hJ ht)⟩
    defined := fun t ht => ⟨hg ht, hg ht⟩
    coupling := fun t => (P.conjugate.probability ⟨t, hg t.2⟩ :
      Measure (P.flow.Slice ⟨t, hg t.2⟩)).map (fun x => (x, x))
    isCoupling := fun t => Measure.isCoupling_diagonal
      (P.conjugate.probability ⟨t, hg t.2⟩ : Measure (P.flow.Slice ⟨t, hg t.2⟩))
    volume_le := P.null_compl.trans_le bot_le
    kernel_cost_le := ?_ }
  intro s t hst
  let s' : C.commonTimes false true := ⟨s, hg s.2, hg s.2⟩
  let t' : C.commonTimes false true := ⟨t, hg t.2, hg t.2⟩
  calc
    _ = ∫⁻ x, C.kernelTransportCost false true s' t' hst (x, x)
        ∂(P.conjugate.probability ⟨t, hg t.2⟩ : Measure (P.flow.Slice ⟨t, hg t.2⟩)) :=
      lintegral_map (C.measurable_kernelTransportCost false true s' t' hst)
        (measurable_id.prodMk measurable_id)
    _ = ∫⁻ _x, (0 : ℝ≥0∞)
        ∂(P.conjugate.probability ⟨t, hg t.2⟩ : Measure (P.flow.Slice ⟨t, hg t.2⟩)) :=
      lintegral_congr (fun x => refl_cost_diagonal P s' t' hst x)
    _ = 0 := lintegral_zero
    _ ≤ _ := bot_le

/-- The diagonal comparison has exactly the missing-time exceptional set. -/
@[simp] theorem BinaryCorrespondence.reflComparison_exceptional (P : MetricFlowPair.{u} I)
    {J : Set ℝ} (hJ : P.IsFullyDefinedOn J) {r : ℝ} (hr : 0 < r) :
    (reflComparison P hJ hr).exceptional = I \ P.times := rfl

/-- The comparison uses the actual diagonal measure at every pair time. -/
@[simp] theorem BinaryCorrespondence.reflComparison_coupling (P : MetricFlowPair.{u} I)
    {J : Set ℝ} (hJ : P.IsFullyDefinedOn J) {r : ℝ} (hr : 0 < r) (t : P.times) :
    (reflComparison P hJ hr).coupling ⟨t, P.subset t.2, fun h => h.2 t.2⟩ =
      (P.conjugate.probability t : Measure (P.flow.Slice t)).map (fun x => (x, x)) := rfl

/-- Every pair fully defined on the retained set has zero intrinsic self-distance. -/
theorem fDistance_self (P : MetricFlowPair.{u} I) {J : Set ℝ} (hJ : P.IsFullyDefinedOn J) :
    fDistance P P J = 0 := by
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have h := fDistance_le_of_comparison P P J (BinaryCorrespondence.refl P)
    (BinaryCorrespondence.reflComparison P hJ (show (0 : ℝ) < ε from hε))
  simpa using h
end Bamler.MetricFlowPair
