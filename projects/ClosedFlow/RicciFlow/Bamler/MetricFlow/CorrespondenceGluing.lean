/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.GeneralAmalgamation
import RicciFlow.Bamler.MetricFlow.CorrespondenceAmbientEmbedding
/-! # Gluing arbitrary correspondences of metric flows
Journal Lemma 5.13, retaining exact time domains and actual ambient embeddings.
The output uses the maximum of the two ambient universes, independently of
the source universe. No temporal regularity or nonemptiness is imposed.
-/
open Set Function
universe u v v'
namespace Bamler.MetricFlow.Correspondence
/-- The first and middle indices of a triple, in their original order. -/
def leftPair : Bool → Fin 3 | false => 0 | true => 1
/-- The middle and last indices of a triple, in their original order. -/
def rightPair : Bool → Fin 3 | false => 1 | true => 2
/-- The first and last indices of a triple, in their original order. -/
def outerPair : Bool → Fin 3 | false => 0 | true => 2
variable {I : Fin 3 → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A B : Set ℝ}
private structure GluingFiber
    (C : Correspondence.{u, v} (fun b => F (leftPair b)) A)
    (D : Correspondence.{u, v'} (fun b => F (rightPair b)) B) (t : (A ∪ B : Set ℝ)) where
  Space : Type (max v v')
  metric : MetricSpace Space
  left : ∀ h : (t : ℝ) ∈ A, C.Space ⟨t, h⟩ → Space
  right : ∀ h : (t : ℝ) ∈ B, D.Space ⟨t, h⟩ → Space
  left_isometry : ∀ h, Isometry (left h)
  right_isometry : ∀ h, Isometry (right h)
  commute : ∀ (hC : (t : ℝ) ∈ C.times true) (hD : (t : ℝ) ∈ D.times false)
    (x : (F 1).Slice ⟨t, C.subset_domain true hC⟩),
    left (C.subset_ambient true hC) (C.embedding true ⟨t, hC⟩ x) =
      right (D.subset_ambient false hD) (D.embedding false ⟨t, hD⟩ x)

attribute [instance] GluingFiber.metric

private theorem nonemptyGluingFiber
    (C : Correspondence.{u, v} (fun b => F (leftPair b)) A)
    (D : Correspondence.{u, v'} (fun b => F (rightPair b)) B) (t : (A ∪ B : Set ℝ)) :
    Nonempty (GluingFiber C D t) := by
  classical
  by_cases hA : (t : ℝ) ∈ A
  · by_cases hB : (t : ℝ) ∈ B
    · by_cases hCD : (t : ℝ) ∈ C.times true ∩ D.times false
      · obtain ⟨Z, m, i, j, hi, hj, hij⟩ := Metric.exists_amalgam
          (C.isometry_embedding true ⟨t, hCD.1⟩)
          (D.isometry_embedding false ⟨t, hCD.2⟩)
        exact ⟨⟨Z, m, fun _ => i, fun _ => j, fun _ => hi, fun _ => hj,
          fun _ _ x => congrFun hij x⟩⟩
      · let : MetricSpace (C.Space ⟨t, hA⟩ ⊕ D.Space ⟨t, hB⟩) := Metric.metricSpaceSum
        exact ⟨⟨C.Space ⟨t, hA⟩ ⊕ D.Space ⟨t, hB⟩, inferInstance,
          fun _ => Sum.inl, fun _ => Sum.inr, fun _ => Metric.isometry_inl,
          fun _ => Metric.isometry_inr, fun hc hd _ => False.elim (hCD ⟨hc, hd⟩)⟩⟩
    · exact ⟨⟨ULift.{v'} (C.Space ⟨t, hA⟩), inferInstance, fun _ => ULift.up,
        fun h => False.elim (hB h), fun _ => Isometry.of_dist_eq (fun _ _ => rfl),
        fun h => False.elim (hB h),
        fun _ hd _ => False.elim (hB (D.subset_ambient false hd))⟩⟩
  · have hB : (t : ℝ) ∈ B := t.2.resolve_left hA
    exact ⟨⟨ULift.{v} (D.Space ⟨t, hB⟩), inferInstance, fun h => False.elim (hA h),
      fun _ => ULift.up, fun h => False.elim (hA h),
      fun _ => Isometry.of_dist_eq (fun _ _ => rfl),
      fun hc _ _ => False.elim (hA (C.subset_ambient true hc))⟩⟩

private noncomputable def gluingFiber
    (C : Correspondence.{u, v} (fun b => F (leftPair b)) A)
    (D : Correspondence.{u, v'} (fun b => F (rightPair b)) B) (t : (A ∪ B : Set ℝ)) :
    GluingFiber C D t := Classical.choice (nonemptyGluingFiber C D t)

noncomputable section
variable (C : Correspondence.{u, v} (fun b => F (leftPair b)) A)
  (D : Correspondence.{u, v'} (fun b => F (rightPair b)) B)
private def gluingSpace (t : (A ∪ B : Set ℝ)) : Type (max v v') := (gluingFiber C D t).Space
private instance gluingMetric (t : (A ∪ B : Set ℝ)) : MetricSpace (gluingSpace C D t) :=
  (gluingFiber C D t).metric
private def gluingTimes : Fin 3 → Set ℝ :=
  Fin.cases (C.times false) (Fin.cases (C.times true ∪ D.times false) (fun _ => D.times true))
private theorem gluingSubsetDomain : ∀ i, gluingTimes C D i ⊆ I i := by
  intro i
  fin_cases i
  · exact C.subset_domain false
  · exact union_subset (C.subset_domain true) (D.subset_domain false)
  · exact D.subset_domain true
private theorem gluingSubsetAmbient : ∀ i, gluingTimes C D i ⊆ A ∪ B := by
  intro i
  fin_cases i
  · exact (C.subset_ambient false).trans subset_union_left
  · exact union_subset ((C.subset_ambient true).trans subset_union_left)
      ((D.subset_ambient false).trans subset_union_right)
  · exact (D.subset_ambient true).trans subset_union_right
private def gluingEmbedding (i : Fin 3) (t : gluingTimes C D i) :
    (F i).Slice ⟨t, gluingSubsetDomain C D i t.2⟩ →
      gluingSpace C D ⟨t, gluingSubsetAmbient C D i t.2⟩ := by
  classical
  revert t
  refine Fin.cases ?_ (Fin.cases ?_ ?_) i
  · intro t
    exact (gluingFiber C D ⟨t, gluingSubsetAmbient C D 0 t.2⟩).left
      (C.subset_ambient false t.2) ∘ C.embedding false t
  · intro t
    by_cases ht : (t : ℝ) ∈ C.times true
    · exact (gluingFiber C D ⟨t, gluingSubsetAmbient C D 1 t.2⟩).left
        (C.subset_ambient true ht) ∘ C.embedding true ⟨t, ht⟩
    · have hd : (t : ℝ) ∈ D.times false := t.2.resolve_left ht
      exact (gluingFiber C D ⟨t, gluingSubsetAmbient C D 1 t.2⟩).right
        (D.subset_ambient false hd) ∘ D.embedding false ⟨t, hd⟩
  · intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    intro t
    exact (gluingFiber C D ⟨t, gluingSubsetAmbient C D 2 t.2⟩).right
      (D.subset_ambient true t.2) ∘ D.embedding true t
private theorem gluingEmbedding_middle (t : gluingTimes C D 1) :
    letI := Classical.propDecidable ((t : ℝ) ∈ C.times true)
    gluingEmbedding C D 1 t =
      if ht : (t : ℝ) ∈ C.times true then
        (gluingFiber C D ⟨t, gluingSubsetAmbient C D 1 t.2⟩).left
          (C.subset_ambient true ht) ∘ C.embedding true ⟨t, ht⟩
      else
        (gluingFiber C D ⟨t, gluingSubsetAmbient C D 1 t.2⟩).right
          (D.subset_ambient false (t.2.resolve_left ht)) ∘
            D.embedding false ⟨t, t.2.resolve_left ht⟩ := rfl
private theorem gluingEmbedding_isometry (i : Fin 3) (t : gluingTimes C D i) :
    Isometry (gluingEmbedding C D i t) := by
  classical
  fin_cases i
  · exact ((gluingFiber C D ⟨t, gluingSubsetAmbient C D 0 t.2⟩).left_isometry _).comp
      (C.isometry_embedding false t)
  · by_cases ht : (t : ℝ) ∈ C.times true
    · have hi := ((gluingFiber C D ⟨t, gluingSubsetAmbient C D 1 t.2⟩).left_isometry
        (C.subset_ambient true ht)).comp (C.isometry_embedding true ⟨t, ht⟩)
      exact (congrArg Isometry
        ((gluingEmbedding_middle C D t).trans (dite_eq_left ht))).mpr hi
    · have hd : (t : ℝ) ∈ D.times false := t.2.resolve_left ht
      have hi := ((gluingFiber C D ⟨t, gluingSubsetAmbient C D 1 t.2⟩).right_isometry
        (D.subset_ambient false hd)).comp (D.isometry_embedding false ⟨t, hd⟩)
      exact (congrArg Isometry
        ((gluingEmbedding_middle C D t).trans (dite_eq_right ht))).mpr hi
  · exact ((gluingFiber C D ⟨t, gluingSubsetAmbient C D 2 t.2⟩).right_isometry _).comp
      (D.isometry_embedding true t)

private def glued : Correspondence.{u, max v v'} F (A ∪ B) where
  Space := gluingSpace C D
  metric := inferInstance
  times := gluingTimes C D
  subset_domain := gluingSubsetDomain C D
  subset_ambient := gluingSubsetAmbient C D
  embedding := gluingEmbedding C D
  isometry_embedding := gluingEmbedding_isometry C D

private def gluedLeft : AmbientEmbedding C
    (((glued C D).reindex leftPair).restrictTime subset_union_left) where
  times_subset b := by
    cases b
    · exact fun t ht => ⟨ht, C.subset_ambient false ht⟩
    · exact fun t ht => ⟨Or.inl ht, C.subset_ambient true ht⟩
  map t := (gluingFiber C D ⟨t, Or.inl t.2⟩).left t.2
  isometry_map t := (gluingFiber C D ⟨t, Or.inl t.2⟩).left_isometry t.2
  map_embedding b t x := by
    classical
    cases b
    · rfl
    · change _ = gluingEmbedding C D 1 ⟨t, Or.inl t.2⟩ x
      rw [gluingEmbedding_middle, dite_eq_left t.2]
      rfl

private def gluedRight : AmbientEmbedding D
    (((glued C D).reindex rightPair).restrictTime subset_union_right) where
  times_subset b := by
    cases b
    · exact fun t ht => ⟨Or.inr ht, D.subset_ambient false ht⟩
    · exact fun t ht => ⟨ht, D.subset_ambient true ht⟩
  map t := (gluingFiber C D ⟨t, Or.inr t.2⟩).right t.2
  isometry_map t := (gluingFiber C D ⟨t, Or.inr t.2⟩).right_isometry t.2
  map_embedding b t x := by
    classical
    cases b
    · by_cases ht : (t : ℝ) ∈ C.times true
      · have hc := (gluingFiber C D ⟨t, Or.inr (D.subset_ambient false t.2)⟩).commute ht t.2 x
        change _ = gluingEmbedding C D 1 ⟨t, Or.inr t.2⟩ x
        rw [gluingEmbedding_middle, dite_eq_left ht]
        exact hc.symm
      · change _ = gluingEmbedding C D 1 ⟨t, Or.inr t.2⟩ x
        rw [gluingEmbedding_middle, dite_eq_right ht]
        rfl
    · rfl

/-- Journal Lemma 5.13: glue two actual correspondences along their common flow.
The ambient time set and the middle embedding domain are the exact unions;
the outside domains are unchanged. The two returned ambient embeddings retain
all original ambient points and all four actual source slice maps. Empty
overlaps and empty ambient slices are allowed. -/
theorem exists_gluing :
    ∃ (E : Correspondence.{u, max v v'} F (A ∪ B)),
      E.times 0 = C.times false ∧ E.times 1 = C.times true ∪ D.times false ∧
      E.times 2 = D.times true ∧
      Nonempty (AmbientEmbedding C ((E.reindex leftPair).restrictTime subset_union_left)) ∧
      Nonempty (AmbientEmbedding D ((E.reindex rightPair).restrictTime subset_union_right)) :=
  ⟨glued C D, rfl, rfl, rfl, ⟨gluedLeft C D⟩, ⟨gluedRight C D⟩⟩
end
end Bamler.MetricFlow.Correspondence
