/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! # Full Euclidean parametrizations centered at a prescribed manifold point -/

public section

noncomputable section

open Set Topology Metric

namespace Smoothability

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Every point of a topological manifold is the center of an open embedding of
the entire model vector space. This supplies the coordinate inputs to the chosen sum. -/
theorem exists_openEmbedding_euclidean_at (p : M) :
    ∃ f : C(E, M), IsOpenEmbedding f ∧ f 0 = p := by
  let φ := chartAt E p
  have hp : φ p ∈ φ.target := φ.map_source (mem_chart_source E p)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (φ.open_target.mem_nhds hp)
  let b := OpenPartialHomeomorph.univBall (φ p) r
  have hb : b.target ⊆ φ.target := by
    simpa only [b, OpenPartialHomeomorph.univBall_target _ hr] using hball
  let ψ := b.trans φ.symm
  have hs : ψ.source = univ := by
    ext x
    change (x ∈ b.source ∧ b x ∈ φ.symm.source) ↔ x ∈ univ
    simp only [b, OpenPartialHomeomorph.univBall_source, mem_univ, true_and, iff_true]
    exact hb (b.map_source (by simp [b]))
  have he := ψ.isOpenEmbedding hs
  refine ⟨⟨ψ, he.continuous⟩, he, ?_⟩
  change φ.symm (b 0) = p
  rw [show b 0 = φ p from OpenPartialHomeomorph.univBall_apply_zero _ _]
  exact φ.left_inv (mem_chart_source E p)

end Smoothability
