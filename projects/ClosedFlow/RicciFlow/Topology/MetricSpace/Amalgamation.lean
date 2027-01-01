/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Gluing
import Mathlib.Topology.MetricSpace.Completion

/-!
# Complete separable amalgams of metric spaces

Mathlib's metric gluing and completion provide common ambient spaces with
commuting isometric embeddings. Empty overlaps are handled by a disjoint sum.
-/

open Set Function TopologicalSpace

/-- Gluing two separable metric spaces along isometries preserves separability. -/
theorem Metric.separableSpace_glueSpace
    {X Y O : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace O] [Nonempty O]
    [SeparableSpace X] [SeparableSpace Y] {f : O → X} {g : O → Y}
    (hf : Isometry f) (hg : Isometry g) :
    SeparableSpace (Metric.GlueSpace hf hg) := by
  let q : X ⊕ Y → Metric.GlueSpace hf hg :=
    Sum.elim (Metric.toGlueL hf hg) (Metric.toGlueR hf hg)
  have hcont : Continuous q :=
    continuous_sum_dom.mpr ⟨(Metric.toGlueL_isometry hf hg).continuous,
      (Metric.toGlueR_isometry hf hg).continuous⟩
  have hsurj : Surjective q := by
    intro z
    refine Quotient.inductionOn z ?_
    intro a
    cases a with
    | inl x => exact ⟨Sum.inl x, rfl⟩
    | inr y => exact ⟨Sum.inr y, rfl⟩
  exact hsurj.denseRange.separableSpace hcont

universe u v w

/-- Two separable metric spaces with isometrically identified overlap embed
in a complete separable common space. Empty overlaps are allowed. -/
theorem Metric.exists_complete_separable_amalgam
    {X : Type u} {Y : Type v} {O : Type w} [MetricSpace X] [MetricSpace Y] [MetricSpace O]
    [SeparableSpace X] [SeparableSpace Y] {f : O → X} {g : O → Y}
    (hf : Isometry f) (hg : Isometry g) :
    ∃ (Z : Type (max u v)) (_ : MetricSpace Z) (_ : CompleteSpace Z) (_ : SeparableSpace Z)
      (i : X → Z) (j : Y → Z), Isometry i ∧ Isometry j ∧ i ∘ f = j ∘ g := by
  classical
  rcases isEmpty_or_nonempty O with hO | hO
  · let : MetricSpace (X ⊕ Y) := Metric.metricSpaceSum
    let Z := UniformSpace.Completion (X ⊕ Y)
    refine ⟨Z, inferInstance, inferInstance, inferInstance,
      (fun x => (Sum.inl x : X ⊕ Y)), (fun y => (Sum.inr y : X ⊕ Y)), ?_, ?_, ?_⟩
    · exact UniformSpace.Completion.coe_isometry.comp (Metric.isometry_inl (X := X) (Y := Y))
    · exact UniformSpace.Completion.coe_isometry.comp (Metric.isometry_inr (X := X) (Y := Y))
    · funext o
      exact isEmptyElim o
  · let : SeparableSpace (Metric.GlueSpace hf hg) := Metric.separableSpace_glueSpace hf hg
    let Z := UniformSpace.Completion (Metric.GlueSpace hf hg)
    let i : X → Z := fun x => Metric.toGlueL hf hg x
    let j : Y → Z := fun y => Metric.toGlueR hf hg y
    refine ⟨Z, inferInstance, inferInstance, inferInstance, i, j, ?_, ?_, ?_⟩
    · exact UniformSpace.Completion.coe_isometry.comp (Metric.toGlueL_isometry hf hg)
    · exact UniformSpace.Completion.coe_isometry.comp (Metric.toGlueR_isometry hf hg)
    · funext o
      exact congrArg (fun z : Metric.GlueSpace hf hg => (z : Z))
        (congrFun (Metric.toGlue_commute hf hg) o)
