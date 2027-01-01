/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MomentPatch

/-! # Placing the support inside an arbitrarily small neighborhood -/

open Metric Set Topology

namespace Real

variable {Y E J A I : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : I → LeviMean Y} {O U L : Set Y} {z : Y → E} {T : Y → E → Y}
  {a b : Y → ℝ} {x : Y} {W : Set Y}

omit [NormedSpace ℝ E] in
/-- An open neighborhood in the ambient space contains a relative
coordinate ball in the larger region. This remains true when the
coordinate image has empty interior. -/
theorem IsMeanChart.small_ball (h : IsMeanChart D O U L z T a b)
    (hx : x ∈ O) (hw : IsOpen W) (xw : x ∈ W) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ closure O, dist (z y) (z x) ≤ R → y ∈ O ∩ W := by
  have hl : x ∈ L := h.subset (subset_closure hx)
  have target : IsOpen ((fun y : L => (y : Y)) ⁻¹' (O ∩ W)) :=
    (h.interior.inter hw).preimage continuous_subtype_val
  obtain ⟨V, hv, eq⟩ := h.coord.isEmbedding.isInducing.isOpen_iff.mp target
  have xv : z x ∈ V := by
    change (⟨x, hl⟩ : L) ∈ (fun y : L => z y) ⁻¹' V
    rw [eq]
    exact ⟨hx, xw⟩
  obtain ⟨R, hr, sub⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds xv)
  refine ⟨R / 2, half_pos hr, fun y hy near => ?_⟩
  have yv : (⟨y, h.subset hy⟩ : L) ∈ (fun y : L => z y) ⁻¹' V :=
    sub (mem_ball.mpr (near.trans_lt (half_lt_self hr)))
  rw [eq] at yv
  exact yv

variable [NormedAddCommGroup A] [NormedSpace ℝ A] {center : J → Y} {chart : J → A → Y}
  {core K : Set Y}

/-- Keep the original smoothing domain. Change only the two radii,
the center, the core and the support. -/
theorem HasMomentPatch.shrink (h : HasMomentPatch E D center chart U core K O)
    (hx : x ∈ O) (hw : IsOpen W) (xw : x ∈ W) :
    ∃ F H : Set Y, x ∈ F ∧ H ⊆ W ∧ HasMomentPatch E D center chart U F H O := by
  obtain ⟨L, z, T, a, b, geom, sz, sa, sb, moments, _⟩ := h.coordinates
  obtain ⟨R, hr, small⟩ := geom.small_ball hx hw xw
  let F := O ∩ z ⁻¹' ball (z x) (R / 2)
  let H := closure O ∩ z ⁻¹' closedBall (z x) R
  have sub : H ⊆ O ∩ W := fun y hy => small y hy.1 (mem_closedBall.mp hy.2)
  have cz := geom.continuous.mono geom.subset
  have fo : IsOpen F :=
    (cz.mono subset_closure).isOpen_inter_preimage geom.interior isOpen_ball
  have hc : IsClosed H := cz.preimage_isClosed_of_isClosed isClosed_closure isClosed_closedBall
  refine ⟨F, H, ⟨hx, mem_ball_self (half_pos hr)⟩, sub.trans inter_subset_right, fo,
    inter_subset_left, hc, sub.trans inter_subset_left, L, z, T, a, b, geom, sz, sa, sb, moments,
    z x, R / 2, R, half_pos hr, half_lt_self hr, fun _ hy => ball_subset_closedBall hy.2, ?_⟩
  intro y hy outside
  exact le_of_not_gt fun lt => outside ⟨subset_closure hy, mem_closedBall.mpr lt.le⟩

end Real
