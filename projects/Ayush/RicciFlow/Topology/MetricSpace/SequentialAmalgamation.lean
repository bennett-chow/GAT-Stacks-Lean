/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.Amalgamation

/-!
# Countable amalgamation of separable metric spaces

Successive binary amalgamation builds a tower of isometric embeddings.
Mathlib's metric inductive limit and its completion give the common ambient
space. The private stages store produced witnesses, not assumed conclusions.
This implements the separable countable-chain case of the paper's
combining-isometric-embeddings lemma (journal Lemma 2.12).
-/

open Set Function TopologicalSpace

namespace Metric

universe u v

private structure AmalgamationStage (E : Type u) [MetricSpace E] where
  Space : Type u
  metric : MetricSpace Space
  separable : SeparableSpace Space
  embed : E → Space
  isom : Isometry embed

attribute [local instance] AmalgamationStage.metric AmalgamationStage.separable

private structure AmalgamationStep
    {X Y : Type u} {O : Type v} [MetricSpace X] [MetricSpace Y] [MetricSpace O]
    (A : AmalgamationStage X) (f : O → X) (g : O → Y) where
  next : AmalgamationStage Y
  map : A.Space → next.Space
  isom : Isometry map
  commute : map ∘ A.embed ∘ f = next.embed ∘ g

private noncomputable def amalgamationStep
    {X Y : Type u} {O : Type v} [MetricSpace X] [MetricSpace Y] [MetricSpace O]
    [SeparableSpace Y] (A : AmalgamationStage X) {f : O → X} {g : O → Y}
    (hf : Isometry f) (hg : Isometry g) : AmalgamationStep A f g :=
  Classical.choice (by
    obtain ⟨Z, mZ, _, sZ, i, j, hi, hj, hcomm⟩ :=
      Metric.exists_complete_separable_amalgam (A.isom.comp hf) hg
    exact ⟨{ next := ⟨Z, mZ, sZ, j, hj⟩, map := i, isom := hi, commute := hcomm }⟩)

private noncomputable def amalgamationStages
    (E : ℕ → Type u) (O : ℕ → Type v)
    [∀ n, MetricSpace (E n)] [∀ n, MetricSpace (O n)]
    [∀ n, SeparableSpace (E n)]
    (f : ∀ n, O n → E n) (g : ∀ n, O n → E (n + 1))
    (hf : ∀ n, Isometry (f n)) (hg : ∀ n, Isometry (g n)) :
    (n : ℕ) → AmalgamationStage (E n)
  | 0 => ⟨E 0, inferInstance, inferInstance, id, isometry_id⟩
  | n + 1 => (amalgamationStep (amalgamationStages E O f g hf hg n) (hf n) (hg n)).next

/-- A countable chain of separable metric spaces, with adjacent overlaps
specified by isometric embeddings, has one complete separable ambient space.
All embeddings commute on the prescribed overlaps, including empty ones. -/
theorem exists_complete_separable_sequential_amalgam
    (E : ℕ → Type u) (O : ℕ → Type v)
    [∀ n, MetricSpace (E n)] [∀ n, MetricSpace (O n)]
    [∀ n, SeparableSpace (E n)]
    (f : ∀ n, O n → E n) (g : ∀ n, O n → E (n + 1))
    (hf : ∀ n, Isometry (f n)) (hg : ∀ n, Isometry (g n)) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompleteSpace Z) (_ : SeparableSpace Z)
      (i : ∀ n, E n → Z), (∀ n, Isometry (i n)) ∧
        ∀ n, i n ∘ f n = i (n + 1) ∘ g n := by
  classical
  let stages := amalgamationStages E O f g hf hg
  let k : ∀ n, (stages n).Space → (stages (n + 1)).Space := fun n =>
    (amalgamationStep (stages n) (hf n) (hg n)).map
  have hk : ∀ n : ℕ, Isometry (k n) := fun n =>
    (amalgamationStep (stages n) (hf n) (hg n)).isom
  let A := Metric.InductiveLimit hk
  let : SeparableSpace A := Metric.separableSpaceInductiveLimit_of_separableSpace hk
  let Z := UniformSpace.Completion A
  let i : ∀ n, E n → Z := fun n =>
    UniformSpace.Completion.coe' ∘ Metric.toInductiveLimit hk n ∘ (stages n).embed
  refine ⟨Z, inferInstance, inferInstance, inferInstance, i, ?_, ?_⟩
  · intro n
    exact UniformSpace.Completion.coe_isometry.comp
      ((Metric.toInductiveLimit_isometry hk n).comp (stages n).isom)
  · intro n
    funext o
    have hstep := congrFun (amalgamationStep (stages n) (hf n) (hg n)).commute o
    have hlim := congrFun (Metric.toInductiveLimit_commute hk n) ((stages n).embed (f n o))
    exact congrArg (fun a : A => (a : Z))
      (hlim.symm.trans (congrArg (Metric.toInductiveLimit hk (n + 1)) hstep))
end Metric
