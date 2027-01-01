/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted choice of a compact chart patch for moving centers.
-/
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Tactic.Linarith

/-! # A single averaging radius for nearby centers

Take a closed coordinate ball inside both the given patch and the
inverse image of the requested neighborhood. Centers in the inner
third leave room for the doubled ball used in the disc argument.
-/

open Set Metric Filter
open scoped Topology

namespace MMPCheck

/-- The compact set K controls the density bound for all the
averaging balls, and their images under the inverse chart lie in O. -/
theorem chart_patch {E M : Type*} [PseudoMetricSpace E] [ProperSpace E] [TopologicalSpace M]
    (c : OpenPartialHomeomorph M E) {p : M} {O : Set M} {D : Set E}
    (hp : p ∈ c.source) (hO : O ∈ 𝓝 p) (hD : D ∈ 𝓝 (c p)) (hd : D ⊆ c.target) :
    ∃ W ∈ 𝓝 p, W ⊆ c.source ∧ ∃ K : Set E, IsCompact K ∧ K ⊆ D ∧ MapsTo c.symm K O ∧
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ W, ball (c x) (2 * r) ⊆ K := by
  have hpre : c.symm ⁻¹' O ∈ 𝓝 (c p) := by
    apply (c.continuousAt_symm (hd (mem_of_mem_nhds hD))).preimage_mem_nhds
    rwa [c.left_inv hp]
  obtain ⟨R, hR, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hD hpre)
  have hr : 0 < R / 3 := by linarith only [hR]
  have hw : c ⁻¹' ball (c p) (R / 3) ∈ 𝓝 p :=
    (c.continuousAt hp).preimage_mem_nhds (ball_mem_nhds _ hr)
  refine ⟨c.source ∩ c ⁻¹' ball (c p) (R / 3), inter_mem (c.open_source.mem_nhds hp) hw,
    inter_subset_left, closedBall (c p) R, isCompact_closedBall _ _,
    fun _ hz => (hsub hz).1, fun _ hz => (hsub hz).2, R / 3, hr, ?_⟩
  intro x hx z hz
  have hxp : dist (c x) (c p) < R / 3 := mem_ball.mp hx.2
  apply mem_closedBall.mpr
  exact (dist_triangle z (c x) (c p)).trans (by linarith only [mem_ball.mp hz, hxp])

end MMPCheck
