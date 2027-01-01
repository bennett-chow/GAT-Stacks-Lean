/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Gluing
/-! # Amalgamation of arbitrary metric spaces
No completeness, separability or nonempty-overlap assumption is required.
The original ambient embeddings and their commuting overlap maps are retained.
-/
open Set Function
universe u v w
/-- Arbitrary metric spaces embed in a common ambient metric space identifying
any prescribed isometric overlap, including an empty overlap. -/
theorem Metric.exists_amalgam
    {X : Type u} {Y : Type v} {O : Type w} [MetricSpace X] [MetricSpace Y] [MetricSpace O]
    {f : O → X} {g : O → Y} (hf : Isometry f) (hg : Isometry g) :
    ∃ (Z : Type (max u v)) (_ : MetricSpace Z) (i : X → Z) (j : Y → Z),
      Isometry i ∧ Isometry j ∧ i ∘ f = j ∘ g := by
  classical
  rcases isEmpty_or_nonempty O with hO | hO
  · let : MetricSpace (X ⊕ Y) := Metric.metricSpaceSum
    refine ⟨X ⊕ Y, inferInstance, Sum.inl, Sum.inr, Metric.isometry_inl,
      Metric.isometry_inr, ?_⟩
    funext o
    exact isEmptyElim o
  · exact ⟨Metric.GlueSpace hf hg, inferInstance, Metric.toGlueL hf hg,
      Metric.toGlueR hf hg, Metric.toGlueL_isometry hf hg,
      Metric.toGlueR_isometry hf hg, Metric.toGlue_commute hf hg⟩
