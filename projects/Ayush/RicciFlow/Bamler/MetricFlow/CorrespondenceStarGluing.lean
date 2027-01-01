/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.PartialStarAmalgamation
import RicciFlow.Bamler.MetricFlow.CorrespondenceAmbientEmbedding
/-! # Countable correspondence gluing over a fixed actual flow -/
open Set Function TopologicalSpace MeasureTheory Filter
open scoped ENNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u

/-- The nth star edge joins the nth sequence flow to the single limit flow. -/
def starIndex (n : ℕ) : Bool → Option ℕ | false => some n | true => none

variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}

private structure StarBase
    (C : ∀ n, Correspondence.{u, u} (fun b => F (starIndex n b)) A) (t : A) where
  Space : Type u
  metric : MetricSpace Space
  separable : SeparableSpace Space
  ofSlice : ∀ h : (t : ℝ) ∈ I none, (F none).Slice ⟨t, h⟩ → Space
  isometry_ofSlice : ∀ h, Isometry (ofSlice h)
  old : ∀ n, (t : ℝ) ∈ (C n).times true → Space → (C n).Space t
  isometry_old : ∀ n h, Isometry (old n h)
  commute : ∀ n (h : (t : ℝ) ∈ (C n).times true)
    (x : (F none).Slice ⟨t, (C n).subset_domain true h⟩),
    old n h (ofSlice ((C n).subset_domain true h) x) = (C n).embedding true ⟨t, h⟩ x

attribute [instance] StarBase.metric StarBase.separable

private theorem nonemptyStarBase
    (C : ∀ n, Correspondence.{u, u} (fun b => F (starIndex n b)) A) (t : A) :
    Nonempty (StarBase C t) := by
  classical
  by_cases ht : (t : ℝ) ∈ I none
  · exact ⟨⟨(F none).Slice ⟨t, ht⟩, inferInstance, inferInstance,
      fun _ => id, fun _ => isometry_id,
      fun n h => (C n).embedding true ⟨t, h⟩,
      fun n h => (C n).isometry_embedding true ⟨t, h⟩, fun _ _ _ => rfl⟩⟩
  · exact ⟨⟨ULift.{u} Empty, inferInstance, inferInstance,
      fun h => False.elim (ht h), fun h => False.elim (ht h),
      fun _ _ x => Empty.elim x.down, fun _ _ x => Empty.elim x.down,
      fun n h => False.elim (ht ((C n).subset_domain true h))⟩⟩

private noncomputable def starBase
    (C : ∀ n, Correspondence.{u, u} (fun b => F (starIndex n b)) A) (t : A) :
    StarBase C t := Classical.choice (nonemptyStarBase C t)

private structure StarFiber
    (C : ∀ n, Correspondence.{u, u} (fun b => F (starIndex n b)) A) (t : A) where
  Space : Type u
  metric : MetricSpace Space
  complete : CompleteSpace Space
  separable : SeparableSpace Space
  map : ∀ n, (C n).Space t → Space
  isometry_map : ∀ n, Isometry (map n)
  base : ∀ h : (t : ℝ) ∈ I none, (F none).Slice ⟨t, h⟩ → Space
  isometry_base : ∀ h, Isometry (base h)
  commute : ∀ n (h : (t : ℝ) ∈ (C n).times true)
    (x : (F none).Slice ⟨t, (C n).subset_domain true h⟩),
    map n ((C n).embedding true ⟨t, h⟩ x) = base ((C n).subset_domain true h) x

attribute [instance] StarFiber.metric StarFiber.complete StarFiber.separable

private theorem nonemptyStarFiber
    (C : ∀ n, Correspondence.{u, u} (fun b => F (starIndex n b)) A)
    [∀ n t, SeparableSpace ((C n).Space t)] (t : A) : Nonempty (StarFiber C t) := by
  classical
  let B := starBase C t
  obtain ⟨Z, mz, cz, sz, k, j, hk, hj, hcomm⟩ :=
    Metric.exists_complete_separable_partial_star_amalgam
      (fun n => (C n).Space t) B.Space (fun n => (t : ℝ) ∈ (C n).times true)
      B.old B.isometry_old
  refine ⟨⟨Z, mz, cz, sz, k, hk, fun h => j ∘ B.ofSlice h,
    fun h => hj.comp (B.isometry_ofSlice h), ?_⟩⟩
  intro n h x
  have hh := congrFun (hcomm n h) (B.ofSlice ((C n).subset_domain true h) x)
  simpa only [Function.comp_apply, B.commute n h x] using hh

private noncomputable def starFiber
    (C : ∀ n, Correspondence.{u, u} (fun b => F (starIndex n b)) A)
    [∀ n t, SeparableSpace ((C n).Space t)] (t : A) : StarFiber C t :=
  Classical.choice (nonemptyStarFiber C t)

private def starTimes
    (C : ∀ n, Correspondence.{u, u} (fun b => F (starIndex n b)) A) : Option ℕ → Set ℝ
  | some n => (C n).times false
  | none => I none ∩ A

private theorem starSubsetDomain
    (C : ∀ n, Correspondence.{u, u} (fun b => F (starIndex n b)) A) :
    ∀ o, starTimes C o ⊆ I o := by
  intro o
  cases o with
  | none => exact inter_subset_left
  | some n => exact (C n).subset_domain false

private theorem starSubsetAmbient
    (C : ∀ n, Correspondence.{u, u} (fun b => F (starIndex n b)) A) :
    ∀ o, starTimes C o ⊆ A := by
  intro o
  cases o with
  | none => exact inter_subset_right
  | some n => exact (C n).subset_ambient false

private noncomputable def starEmbedding
    (C : ∀ n, Correspondence.{u, u} (fun b => F (starIndex n b)) A)
    [∀ n t, SeparableSpace ((C n).Space t)] (o : Option ℕ) (t : starTimes C o) :
    (F o).Slice ⟨t, starSubsetDomain C o t.property⟩ →
      (starFiber C ⟨t, starSubsetAmbient C o t.property⟩).Space := by
  cases o with
  | none => exact (starFiber C ⟨t, t.property.2⟩).base t.property.1
  | some n => exact (starFiber C _).map n ∘ (C n).embedding false t

private theorem starEmbedding_isometry
    (C : ∀ n, Correspondence.{u, u} (fun b => F (starIndex n b)) A)
    [∀ n t, SeparableSpace ((C n).Space t)] (o : Option ℕ) (t : starTimes C o) :
    Isometry (starEmbedding C o t) := by
  cases o with
  | none => exact (starFiber C ⟨t, t.property.2⟩).isometry_base t.property.1
  | some n => exact ((starFiber C _).isometry_map n).comp ((C n).isometry_embedding false t)

private noncomputable def starGluing
    (C : ∀ n, Correspondence.{u, u} (fun b => F (starIndex n b)) A)
    [∀ n t, SeparableSpace ((C n).Space t)] : Correspondence.{u, u} F A where
  Space t := (starFiber C t).Space
  metric t := (starFiber C t).metric
  times := starTimes C
  subset_domain := starSubsetDomain C
  subset_ambient := starSubsetAmbient C
  embedding := starEmbedding C
  isometry_embedding := starEmbedding_isometry C

private noncomputable def starAmbientEmbedding
    (C : ∀ n, Correspondence.{u, u} (fun b => F (starIndex n b)) A)
    [∀ n t, SeparableSpace ((C n).Space t)] (n : ℕ) :
    AmbientEmbedding (C n) ((starGluing C).reindex (starIndex n)) where
  times_subset b := by
    cases b with
    | false => exact subset_rfl
    | true => exact subset_inter ((C n).subset_domain true) ((C n).subset_ambient true)
  map t := (starFiber C t).map n
  isometry_map t := (starFiber C t).isometry_map n
  map_embedding b t x := by
    cases b with
    | false => rfl
    | true => exact (starFiber C ⟨t, (C n).subset_ambient true t.property⟩).commute n t.property x

/-- Glue countably many actual binary correspondences over one fixed flow.
Construct complete separable common ambients; every original ambient embeds
isometrically with all source maps commuting. Each old embedding domain is
retained EXACTLY, while the fixed-flow domain becomes its ENTIRE actual domain
inside A. Original fixed-flow embedding domains may vary or be empty. -/
theorem exists_complete_separable_star_gluing
    (C : ∀ n, Correspondence.{u, u} (fun b => F (starIndex n b)) A)
    [∀ n t, SeparableSpace ((C n).Space t)] :
    ∃ D : Correspondence.{u, u} F A,
      (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, SeparableSpace (D.Space t)) ∧
      (∀ n, D.times (some n) = (C n).times false) ∧ D.times none = I none ∩ A ∧
      Nonempty (∀ n, AmbientEmbedding (C n) (D.reindex (starIndex n))) := by
  exact ⟨starGluing C, fun t => (starFiber C t).complete,
    fun t => (starFiber C t).separable, fun _ => rfl, rfl, ⟨starAmbientEmbedding C⟩⟩
end Bamler.MetricFlow.Correspondence
