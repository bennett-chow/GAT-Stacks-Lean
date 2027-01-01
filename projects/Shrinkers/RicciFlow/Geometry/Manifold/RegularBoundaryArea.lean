/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.RegularBoundaryVolume
import RicciFlow.Analysis.Integration.Measure.HausdorffLocalComparison
import RicciFlow.Analysis.Integration.Measure.EuclideanRiemannianHausdorff
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Finite Hausdorff area of compact C1 regular frontiers -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Manifold
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Manifold

/-- A bounded portion of a coordinate hyperplane has finite normalized area. -/
theorem hausdorff_coordinate_hyperplane_closedBall_lt_top {n : ℕ} (r : ℝ) :
    Measure.euclideanHausdorffMeasure n
      ({y : EuclideanSpace ℝ (Fin (n + 1)) | y 0 = 0} ∩ Metric.closedBall 0 r) < ⊤ := by
  let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
    PiLp.proj 2 (fun _ : Fin (n + 1) => ℝ) 0
  have hL : L ≠ 0 := by
    intro h
    have hh := congrArg (fun A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ =>
      A (EuclideanSpace.single 0 1)) h
    simp [L] at hh
  have hdim := RicciFlow.Analysis.finrank_scalar_kernel hL
  have himage : (Subtype.val : L.ker → EuclideanSpace ℝ (Fin (n + 1))) ''
      Metric.closedBall 0 r = {y | y 0 = 0} ∩ Metric.closedBall 0 r := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, by simpa only [Metric.mem_closedBall, dist_zero_right,
        Submodule.norm_coe] using hz⟩
    · rintro ⟨hy, hr⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖y‖ ≤ r
      simpa only [Metric.mem_closedBall, dist_zero_right] using hr
  rw [← himage, isometry_subtype_coe.euclideanHausdorffMeasure_image]
  have hm := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := L.ker)
  rw [hdim] at hm
  rw [hm]
  exact (isCompact_closedBall (0 : L.ker) r).measure_lt_top

/-- C1 inverse charts give a finite-area neighborhood of each frontier point. -/
theorem HasRegularBoundary.exists_open_frontier_area_lt_top {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : HasRegularBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1 S)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ frontier S) :
    ∃ U, IsOpen U ∧ x ∈ U ∧
      Measure.euclideanHausdorffMeasure n (frontier S ∩ U) < ⊤ := by
  obtain ⟨e, hxe, _, hei, _, hfront⟩ := hS.exists_C1_flattening hx
  have hext : e x ∈ e.target := e.map_source hxe
  have hci : ContDiffAt ℝ 1 (e.symm : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1))) (e x) :=
    (hei (e x) hext).contDiffAt (e.open_target.mem_nhds hext)
  obtain ⟨K, V, hV, hLip⟩ := hci.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hV (e.open_target.mem_nhds hext))
  let U := e.source ∩ e ⁻¹' Metric.ball (e x) r
  have hUopen : IsOpen U := e.isOpen_inter_preimage (s := Metric.ball (e x) r)
    Metric.isOpen_ball
  have hxU : x ∈ U := by
    exact ⟨hxe, Metric.mem_ball_self (x := e x) hr⟩
  refine ⟨U, hUopen, hxU, ?_⟩
  let A := {y : EuclideanSpace ℝ (Fin (n + 1)) | y 0 = 0} ∩
    Metric.ball (e x) r
  have hAV : A ⊆ V := fun _ hy => (hball hy.2).1
  have hAfinite : Measure.euclideanHausdorffMeasure n A < ⊤ := by
    have hsub : A ⊆ {y | y 0 = 0} ∩ Metric.closedBall 0 (‖e x‖ + r) := by
      intro y hy
      refine ⟨hy.1, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hh : ‖y‖ ≤ ‖y - e x‖ + ‖e x‖ := norm_le_norm_sub_add y (e x)
      have hd : ‖y - e x‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hy.2
      linarith
    exact (measure_mono hsub).trans_lt
      (hausdorff_coordinate_hyperplane_closedBall_lt_top (‖e x‖ + r))
  have him : frontier S ∩ U ⊆ e.symm '' A := by
    intro y hy
    exact ⟨e y, ⟨hfront y ⟨hy.1, hy.2.1⟩, hy.2.2⟩, e.left_inv hy.2.1⟩
  calc
    Measure.euclideanHausdorffMeasure n (frontier S ∩ U) ≤
        Measure.euclideanHausdorffMeasure n (e.symm '' A) := measure_mono him
    _ ≤ (K : ℝ≥0∞) ^ n * Measure.euclideanHausdorffMeasure n A :=
      RicciFlow.Analysis.Integration.Measure.euclideanHausdorffMeasure_image_le_of_lipschitzOn
        (hLip.mono hAV) n
    _ < ⊤ := ENNReal.mul_lt_top (by finiteness) hAfinite

/-- A compact C1 regular frontier has finite actual normalized Euclidean area. -/
theorem HasRegularBoundary.euclideanHausdorff_frontier_lt_top {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : HasRegularBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1 S)
    (hK : IsCompact (frontier S)) :
    Measure.euclideanHausdorffMeasure n (frontier S) < ⊤ := by
  apply hK.measure_lt_top_of_nhdsWithin
  intro x hx
  obtain ⟨U, hU, hxU, hfinite⟩ := hS.exists_open_frontier_area_lt_top hx
  exact ⟨frontier S ∩ U,
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU)), hfinite⟩

/-- The finite C1 frontier area is the actual Riemannian boundary-area
quantity used by the receiving pseudolocality contract. -/
theorem HasRegularBoundary.boundaryArea_euclidean_lt_top {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : HasRegularBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1 S)
    (hK : IsCompact (frontier S)) :
    RicciFlow.Analysis.Integration.Measure.boundaryArea
      (DifferentialGeometry.euclideanMetric (E := EuclideanSpace ℝ (Fin (n + 1)))) S < ⊤ := by
  rw [RicciFlow.Analysis.Integration.Measure.boundaryArea_euclideanMetric,
    Nat.add_sub_cancel]
  exact hS.euclideanHausdorff_frontier_lt_top hK

end RicciFlow.Geometry.Manifold
