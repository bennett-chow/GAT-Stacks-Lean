/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.SequentialAmalgamation
import RicciFlow.Bamler.MetricFlow.CorrespondenceAmbientEmbedding
/-! # Countable gluing of actual adjacent correspondences -/
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v

/-- The two endpoints of the nth edge in a sequential family. -/
def adjacentIndex (n : ℕ) : Bool → ℕ | false => n | true => n + 1

variable {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ}

private structure SequentialOverlap
    (C : ∀ n, Correspondence.{u, v} (fun b => F (adjacentIndex n b)) A)
    (n : ℕ) (t : A) where
  Space : Type u
  metric : MetricSpace Space
  left : Space → (C n).Space t
  right : Space → (C (n + 1)).Space t
  left_isometry : Isometry left
  right_isometry : Isometry right
  lift : ∀ (hL : (t : ℝ) ∈ (C n).times true)
    (hR : (t : ℝ) ∈ (C (n + 1)).times false)
    (x : (F (n + 1)).Slice ⟨t, (C n).subset_domain true hL⟩),
    ∃ y : Space, left y = (C n).embedding true ⟨t, hL⟩ x ∧
      right y = (C (n + 1)).embedding false ⟨t, hR⟩ x

attribute [instance] SequentialOverlap.metric

private theorem nonemptySequentialOverlap
    (C : ∀ n, Correspondence.{u, v} (fun b => F (adjacentIndex n b)) A)
    (n : ℕ) (t : A) : Nonempty (SequentialOverlap C n t) := by
  classical
  by_cases h : (t : ℝ) ∈ (C n).times true ∩ (C (n + 1)).times false
  · exact ⟨⟨(F (n + 1)).Slice ⟨t, (C n).subset_domain true h.1⟩,
      inferInstance, (C n).embedding true ⟨t, h.1⟩,
      (C (n + 1)).embedding false ⟨t, h.2⟩,
      (C n).isometry_embedding true _, (C (n + 1)).isometry_embedding false _,
      fun _ _ x => ⟨x, rfl, rfl⟩⟩⟩
  · exact ⟨⟨ULift.{u} Empty, inferInstance, fun x => Empty.elim x.down,
      fun x => Empty.elim x.down, fun x => Empty.elim x.down,
      fun x => Empty.elim x.down, fun hL hR _ => False.elim (h ⟨hL, hR⟩)⟩⟩

private noncomputable def sequentialOverlap
    (C : ∀ n, Correspondence.{u, v} (fun b => F (adjacentIndex n b)) A)
    (n : ℕ) (t : A) : SequentialOverlap C n t :=
  Classical.choice (nonemptySequentialOverlap C n t)

private structure SequentialFiber
    (C : ∀ n, Correspondence.{u, v} (fun b => F (adjacentIndex n b)) A) (t : A) where
  Space : Type v
  metric : MetricSpace Space
  complete : CompleteSpace Space
  separable : SeparableSpace Space
  map : ∀ n, (C n).Space t → Space
  isometry_map : ∀ n, Isometry (map n)
  commute : ∀ n (hL : (t : ℝ) ∈ (C n).times true)
    (hR : (t : ℝ) ∈ (C (n + 1)).times false)
    (x : (F (n + 1)).Slice ⟨t, (C n).subset_domain true hL⟩),
    map n ((C n).embedding true ⟨t, hL⟩ x) =
      map (n + 1) ((C (n + 1)).embedding false ⟨t, hR⟩ x)

attribute [instance] SequentialFiber.metric SequentialFiber.complete SequentialFiber.separable

private theorem nonemptySequentialFiber
    (C : ∀ n, Correspondence.{u, v} (fun b => F (adjacentIndex n b)) A)
    [∀ n t, SeparableSpace ((C n).Space t)] (t : A) : Nonempty (SequentialFiber C t) := by
  classical
  obtain ⟨Z, mz, cz, sz, k, hk, hcomm⟩ := Metric.exists_complete_separable_sequential_amalgam
    (fun n => (C n).Space t) (fun n => (sequentialOverlap C n t).Space)
    (fun n => (sequentialOverlap C n t).left) (fun n => (sequentialOverlap C n t).right)
    (fun n => (sequentialOverlap C n t).left_isometry)
    (fun n => (sequentialOverlap C n t).right_isometry)
  refine ⟨⟨Z, mz, cz, sz, k, hk, ?_⟩⟩
  intro n hL hR x
  obtain ⟨y, hleft, hright⟩ := (sequentialOverlap C n t).lift hL hR x
  have h := congrFun (hcomm n) y
  simpa only [Function.comp_apply, hleft, hright] using h

private noncomputable def sequentialFiber
    (C : ∀ n, Correspondence.{u, v} (fun b => F (adjacentIndex n b)) A)
    [∀ n t, SeparableSpace ((C n).Space t)] (t : A) : SequentialFiber C t :=
  Classical.choice (nonemptySequentialFiber C t)

private def sequentialTimes
    (C : ∀ n, Correspondence.{u, v} (fun b => F (adjacentIndex n b)) A) : ℕ → Set ℝ
  | 0 => (C 0).times false
  | n + 1 => (C n).times true ∪ (C (n + 1)).times false

private theorem sequentialSubsetDomain
    (C : ∀ n, Correspondence.{u, v} (fun b => F (adjacentIndex n b)) A) :
    ∀ n, sequentialTimes C n ⊆ I n := by
  intro n
  cases n with
  | zero => exact (C 0).subset_domain false
  | succ n => exact union_subset ((C n).subset_domain true) ((C (n + 1)).subset_domain false)

private theorem sequentialSubsetAmbient
    (C : ∀ n, Correspondence.{u, v} (fun b => F (adjacentIndex n b)) A) :
    ∀ n, sequentialTimes C n ⊆ A := by
  intro n
  cases n with
  | zero => exact (C 0).subset_ambient false
  | succ n => exact union_subset ((C n).subset_ambient true) ((C (n + 1)).subset_ambient false)

private noncomputable def sequentialEmbedding
    (C : ∀ n, Correspondence.{u, v} (fun b => F (adjacentIndex n b)) A)
    [∀ n t, SeparableSpace ((C n).Space t)] (n : ℕ) (t : sequentialTimes C n) :
    (F n).Slice ⟨t, sequentialSubsetDomain C n t.property⟩ →
      (sequentialFiber C ⟨t, sequentialSubsetAmbient C n t.property⟩).Space := by
  classical
  cases n with
  | zero => exact (sequentialFiber C _).map 0 ∘ (C 0).embedding false t
  | succ n =>
    by_cases ht : (t : ℝ) ∈ (C n).times true
    · exact (sequentialFiber C _).map n ∘ (C n).embedding true ⟨t, ht⟩
    · exact (sequentialFiber C _).map (n + 1) ∘
        (C (n + 1)).embedding false ⟨t, t.property.resolve_left ht⟩

private theorem sequentialEmbedding_isometry
    (C : ∀ n, Correspondence.{u, v} (fun b => F (adjacentIndex n b)) A)
    [∀ n t, SeparableSpace ((C n).Space t)] (n : ℕ) (t : sequentialTimes C n) :
    Isometry (sequentialEmbedding C n t) := by
  classical
  cases n with
  | zero => exact ((sequentialFiber C _).isometry_map 0).comp ((C 0).isometry_embedding false t)
  | succ n =>
    by_cases ht : (t : ℝ) ∈ (C n).times true
    · simp only [sequentialEmbedding, dite_eq_left ht]
      exact ((sequentialFiber C _).isometry_map n).comp ((C n).isometry_embedding true _)
    · simp only [sequentialEmbedding, dite_eq_right ht]
      exact ((sequentialFiber C _).isometry_map (n + 1)).comp
        ((C (n + 1)).isometry_embedding false _)

private noncomputable def sequentialGluing
    (C : ∀ n, Correspondence.{u, v} (fun b => F (adjacentIndex n b)) A)
    [∀ n t, SeparableSpace ((C n).Space t)] : Correspondence.{u, v} F A where
  Space t := (sequentialFiber C t).Space
  metric t := (sequentialFiber C t).metric
  times := sequentialTimes C
  subset_domain := sequentialSubsetDomain C
  subset_ambient := sequentialSubsetAmbient C
  embedding := sequentialEmbedding C
  isometry_embedding := sequentialEmbedding_isometry C

private noncomputable def sequentialAmbientEmbedding
    (C : ∀ n, Correspondence.{u, v} (fun b => F (adjacentIndex n b)) A)
    [∀ n t, SeparableSpace ((C n).Space t)] (n : ℕ) :
    AmbientEmbedding (C n) ((sequentialGluing C).reindex (adjacentIndex n)) where
  times_subset b := by
    cases b with
    | false =>
      cases n with
      | zero => exact subset_rfl
      | succ n => exact subset_union_right
    | true => exact subset_union_left
  map t := (sequentialFiber C t).map n
  isometry_map t := (sequentialFiber C t).isometry_map n
  map_embedding b t x := by
    classical
    cases b with
    | false =>
      cases n with
      | zero => rfl
      | succ n =>
        by_cases ht : (t : ℝ) ∈ (C n).times true
        · change _ = sequentialEmbedding C (n + 1) ⟨t, Or.inr t.property⟩ x
          simp only [sequentialEmbedding, dite_eq_left ht]
          exact ((sequentialFiber C
            ⟨t, (C (n + 1)).subset_ambient false t.property⟩).commute n ht t.property x).symm
        · change _ = sequentialEmbedding C (n + 1) ⟨t, Or.inr t.property⟩ x
          simp only [sequentialEmbedding, dite_eq_right ht]
          rfl
    | true =>
      change _ = sequentialEmbedding C (n + 1) ⟨t, Or.inl t.property⟩ x
      simp only [sequentialEmbedding, dite_eq_left t.property]
      rfl

/-- Glue a countable chain of actual adjacent correspondences into complete
separable ambient slices. Original ambient slices need only be separable.
Every original ambient embeds isometrically, and every actual source embedding
commutes. Each interior time domain is EXACTLY the union of its two original
embedding domains; an absent overlap is handled by the empty metric space.
No common time domain or pre-existing global ambient family is assumed. -/
theorem exists_complete_separable_sequential_gluing
    (C : ∀ n, Correspondence.{u, v} (fun b => F (adjacentIndex n b)) A)
    [∀ n t, SeparableSpace ((C n).Space t)] :
    ∃ D : Correspondence.{u, v} F A,
      (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, SeparableSpace (D.Space t)) ∧
      D.times 0 = (C 0).times false ∧
      (∀ n, D.times (n + 1) = (C n).times true ∪ (C (n + 1)).times false) ∧
      Nonempty (∀ n, AmbientEmbedding (C n) (D.reindex (adjacentIndex n))) := by
  exact ⟨sequentialGluing C, fun t => (sequentialFiber C t).complete,
    fun t => (sequentialFiber C t).separable, rfl, fun _ => rfl,
    ⟨sequentialAmbientEmbedding C⟩⟩

end Bamler.MetricFlow.Correspondence
