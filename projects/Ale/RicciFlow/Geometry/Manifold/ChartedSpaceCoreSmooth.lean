/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! # Smooth manifolds from actual charted-space cores -/

noncomputable section
open Set Manifold
open scoped Topology ContDiff Manifold
namespace ChartedSpaceCore
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option backward.isDefEq.respectTransparency false in
/-- A charted-space core whose actual transitions are smooth defines a
smooth manifold for its constructed topology and charted-space structure. -/
theorem isManifold_of_contDiffOn (c : ChartedSpaceCore E M) {n : ℕ∞ω}
    (h : ∀ e e' : PartialEquiv M E, e ∈ c.atlas → e' ∈ c.atlas →
      ContDiffOn ℝ n (e.symm.trans e') (e.symm.trans e').source) :
    let : TopologicalSpace M := c.toTopologicalSpace
    let : ChartedSpace E M := c.toChartedSpace
    IsManifold 𝓘(ℝ, E) n M := by
  let : TopologicalSpace M := c.toTopologicalSpace
  let : ChartedSpace E M := c.toChartedSpace
  apply _root_.isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ ⋃ (d : PartialEquiv M E) (hd : d ∈ c.atlas),
    {c.openPartialHomeomorph d hd} at he
  change e' ∈ ⋃ (d : PartialEquiv M E) (hd : d ∈ c.atlas),
    {c.openPartialHomeomorph d hd} at he'
  simp only [mem_iUnion, mem_singleton_iff] at he he'
  obtain ⟨d, hd, rfl⟩ := he
  obtain ⟨d', hd', rfl⟩ := he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ]
  exact h d d' hd hd'

end ChartedSpaceCore
