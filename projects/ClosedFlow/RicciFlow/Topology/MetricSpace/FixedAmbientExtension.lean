/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.GeneralAmalgamation
import RicciFlow.MeasureTheory.GromovWassersteinOne.CommonEmbedding
import Mathlib.Topology.MetricSpace.Kuratowski
/-! # Extend two nearby models around a fixed arbitrary ambient -/
universe u v w
open Set Function TopologicalSpace
open scoped ENNReal
namespace Metric
/-- Glue two actual nearby-slice models onto a fixed arbitrary ambient. The
ambient universe is PRESERVED, even when the source universe is larger, and
all cross costs of both supplied models are exactly preserved. -/
theorem exists_extend_two_common_embeddings
    {X₀ X₁ Y₀ Y₁ : Type u} {Z : Type v}
    [MetricSpace X₀] [MetricSpace X₁] [MetricSpace Y₀] [MetricSpace Y₁] [MetricSpace Z]
    (a : CommonEmbedding X₀ X₁) (b : CommonEmbedding Y₀ Y₁)
    (f : X₁ → Z) (g : Y₁ → Z) (hf : Isometry f) (hg : Isometry g) :
    ∃ (W : Type v) (_ : MetricSpace W) (e : Z → W) (i : X₀ → W) (j : Y₀ → W),
      Isometry e ∧ Isometry i ∧ Isometry j ∧
      (∀ x y, edist (i x) (e (f y)) = edist (a.left x) (a.right y)) ∧
      (∀ x y, edist (j x) (e (g y)) = edist (b.left x) (b.right y)) := by
  let k := kuratowskiEmbedding a.Space
  let l := kuratowskiEmbedding b.Space
  have hk : Isometry k := kuratowskiEmbedding.isometry _
  have hl : Isometry l := kuratowskiEmbedding.isometry _
  obtain ⟨W₁, m₁, i₁, j₁, hi₁, hj₁, hc₁⟩ :=
    Metric.exists_amalgam (hk.comp a.isometry_right) hf
  obtain ⟨W, m, i₂, j₂, hi₂, hj₂, hc₂⟩ :=
    Metric.exists_amalgam (hj₁.comp hg) (hl.comp b.isometry_right)
  refine ⟨W, m, i₂ ∘ j₁, i₂ ∘ i₁ ∘ k ∘ a.left, j₂ ∘ l ∘ b.left,
    hi₂.comp hj₁, hi₂.comp (hi₁.comp (hk.comp a.isometry_left)),
    hj₂.comp (hl.comp b.isometry_left), ?_, ?_⟩
  · intro x y
    change edist (i₂ (i₁ (k (a.left x)))) (i₂ (j₁ (f y))) = _
    have hcomm : i₁ (k (a.right y)) = j₁ (f y) := congrFun hc₁ y
    rw [hi₂.edist_eq, ← hcomm]
    exact (hi₁.edist_eq _ _).trans (hk.edist_eq _ _)
  · intro x y
    change edist (j₂ (l (b.left x))) (i₂ (j₁ (g y))) = _
    have hcomm : i₂ (j₁ (g y)) = j₂ (l (b.right y)) := congrFun hc₂ y
    rw [hcomm]
    exact (hj₂.edist_eq _ _).trans (hl.edist_eq _ _)
end Metric
