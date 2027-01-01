/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.EuclideanNeighborhood
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Manifold.Diffeomorph

/-! # Full smooth Euclidean coordinates centered at a prescribed point -/

public section
noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace Smoothability

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A smooth manifold admits a full Euclidean coordinate parametrization at every
point, smooth in both directions on its actual source and target. -/
theorem exists_smooth_euclidean_parametrization_at (p : M) :
    ∃ ψ : OpenPartialHomeomorph E M, ψ.source = univ ∧ ψ 0 = p ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ.symm ψ.target := by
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
  refine ⟨ψ, hs, ?_, ?_, ?_⟩
  · change φ.symm (b 0) = p
    rw [show b 0 = φ p from OpenPartialHomeomorph.univBall_apply_zero _ _]
    exact φ.left_inv (mem_chart_source E p)
  · exact contMDiffOn_chart_symm.comp_contMDiff
      OpenPartialHomeomorph.contDiff_univBall.contMDiff
      (fun x => hb (b.map_source (by simp [b])))
  · have hb' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ b.symm b.target := by
      rw [show b.target = ball (φ p) r from OpenPartialHomeomorph.univBall_target _ hr]
      exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn
    exact hb'.comp (contMDiffOn_chart.mono fun _ hx => hx.1) (fun _ hx => hx.2)

end Smoothability
