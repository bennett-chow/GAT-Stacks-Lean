/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.SequentialAmalgamation
/-! # Complete separable amalgamation with partially supplied common-base embeddings -/
open Set Function TopologicalSpace
namespace Metric
universe u

private structure StarStage (E O : Type u) [MetricSpace E] [MetricSpace O]
    (valid : Prop) (f : valid → O → E) where
  Space : Type u
  metric : MetricSpace Space
  complete : CompleteSpace Space
  separable : SeparableSpace Space
  embed : E → Space
  base : O → Space
  isometry_embed : Isometry embed
  isometry_base : Isometry base
  commute : ∀ h, embed ∘ f h = base

attribute [instance] StarStage.metric StarStage.complete StarStage.separable

private theorem nonemptyStarStage
    (E O : Type u) [MetricSpace E] [MetricSpace O]
    [SeparableSpace E] [SeparableSpace O] (valid : Prop)
    (f : valid → O → E) (hf : ∀ h, Isometry (f h)) : Nonempty (StarStage E O valid f) := by
  classical
  by_cases h : valid
  · let Z := UniformSpace.Completion E
    exact ⟨⟨Z, inferInstance, inferInstance, inferInstance,
      UniformSpace.Completion.coe', UniformSpace.Completion.coe' ∘ f h,
      UniformSpace.Completion.coe_isometry,
      UniformSpace.Completion.coe_isometry.comp (hf h), fun _ => rfl⟩⟩
  · let f0 : ULift.{u} Empty → E := fun x => Empty.elim x.down
    let g0 : ULift.{u} Empty → O := fun x => Empty.elim x.down
    have hf0 : Isometry f0 := fun x => Empty.elim x.down
    have hg0 : Isometry g0 := fun x => Empty.elim x.down
    obtain ⟨Z, mz, cz, sz, i, j, hi, hj, _⟩ := exists_complete_separable_amalgam hf0 hg0
    exact ⟨⟨Z, mz, cz, sz, i, j, hi, hj, fun hh => False.elim (h hh)⟩⟩

private noncomputable def starStage
    (E O : Type u) [MetricSpace E] [MetricSpace O]
    [SeparableSpace E] [SeparableSpace O] (valid : Prop)
    (f : valid → O → E) (hf : ∀ h, Isometry (f h)) : StarStage E O valid f :=
  Classical.choice (nonemptyStarStage E O valid f hf)

/-- Adjoin an isometric copy of a separable base to a separable ambient and
complete it. If an original base embedding is supplied, the actual ambient map
commutes with it exactly; otherwise construct a disjoint copy. Empty bases and
ambients are allowed. The common carrier stays in the original universe. -/
theorem exists_complete_separable_extension_with_base
    (E O : Type u) [MetricSpace E] [MetricSpace O]
    [SeparableSpace E] [SeparableSpace O] (valid : Prop)
    (f : valid → O → E) (hf : ∀ h, Isometry (f h)) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompleteSpace Z) (_ : SeparableSpace Z)
      (i : E → Z) (j : O → Z), Isometry i ∧ Isometry j ∧ ∀ h, i ∘ f h = j := by
  obtain ⟨S⟩ := nonemptyStarStage E O valid f hf
  exact ⟨S.Space, S.metric, S.complete, S.separable, S.embed, S.base,
    S.isometry_embed, S.isometry_base, S.commute⟩

/-- Countably many separable metric ambients and a separable common base
embed into ONE complete separable common ambient, even if the original base embedding
is supplied only for an arbitrary subset of indices. Every original ambient
embeds isometrically, and ALL supplied base embeddings agree with the same
actual base map. Missing original embeddings are constructed before gluing. -/
theorem exists_complete_separable_partial_star_amalgam
    (E : ℕ → Type u) (O : Type u)
    [∀ n, MetricSpace (E n)] [MetricSpace O]
    [∀ n, SeparableSpace (E n)] [SeparableSpace O]
    (valid : ℕ → Prop) (f : ∀ n, valid n → O → E n)
    (hf : ∀ n h, Isometry (f n h)) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompleteSpace Z) (_ : SeparableSpace Z)
      (i : ∀ n, E n → Z) (j : O → Z),
      (∀ n, Isometry (i n)) ∧ Isometry j ∧ ∀ n h, i n ∘ f n h = j := by
  classical
  let S n := starStage (E n) O (valid n) (f n) (hf n)
  obtain ⟨Z, mz, cz, sz, k, hk, hcomm⟩ := exists_complete_separable_sequential_amalgam
    (fun n => (S n).Space) (fun _ => O) (fun n => (S n).base)
    (fun n => (S (n + 1)).base) (fun n => (S n).isometry_base)
    (fun n => (S (n + 1)).isometry_base)
  have hb (n : ℕ) : k n ∘ (S n).base = k 0 ∘ (S 0).base := by
    induction n with
    | zero => rfl
    | succ n ih => exact (hcomm n).symm.trans ih
  refine ⟨Z, mz, cz, sz, fun n => k n ∘ (S n).embed, k 0 ∘ (S 0).base,
    fun n => (hk n).comp (S n).isometry_embed, (hk 0).comp (S 0).isometry_base, ?_⟩
  intro n h
  rw [Function.comp_assoc, (S n).commute h]
  exact hb n
end Metric
