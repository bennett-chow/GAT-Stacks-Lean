/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialLineGradient
import RicciFlow.Geometry.Flow.RicciFlow.NativeAffineCommutation

/-! # Real Hessian from the first derivative of the plane trace -/

noncomputable section

open Filter Set Metric
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

open ContinuousLinearMap
open private direction_hessian from RicciFlow.Geometry.Flow.RicciFlow.NativeAffineCommutation

private theorem trace_diff (u : E → ℝ) (z v w : E) (hu : ContDiffAt ℝ ∞ u z) :
    spatialPlaneTrace (fun p => fderiv ℝ u p w) z v =
      fderiv ℝ (fun p => spatialPlaneTrace u p v) z w := by
  let H := fderiv ℝ (fderiv ℝ u)
  have hh : DifferentiableAt ℝ H z :=
    ((hu.fderiv_right (m := ∞) (by simp)).fderiv_right (m := 1) (by simp)).differentiableAt_one
  have dw : nativeAffineJet (fun _ : E => w) 0 :=
    ⟨fun x => hasFDerivAt_const w x, fun _ => by simp⟩
  have hs (a : E) : fderiv ℝ (fderiv ℝ (fun x => fderiv ℝ u x w)) z a a =
      fderiv ℝ H z w a a := by
    simpa only [H, zero_apply, map_zero, add_zero] using
      direction_hessian u z hu (fun _ => w) 0 dw a
  have ds (a : E) : DifferentiableAt ℝ (fun x => H x a a) z :=
    (hh.clm_apply (differentiableAt_const a)).clm_apply (differentiableAt_const a)
  have eq (a : E) : fderiv ℝ (fun x => H x a a) z w = fderiv ℝ H z w a a := by
    rw [fderiv_clm_apply (hh.clm_apply (differentiableAt_const a)) (differentiableAt_const a),
      fderiv_clm_apply hh (differentiableAt_const a)]
    simp
  unfold spatialPlaneTrace
  rw [hs, hs, fderiv_fun_add (ds v) (ds _), add_apply, eq, eq]

/-- Use the inner half of the ball for the second reflection. No bound
on a full Hessian of the solution enters the right hand side. -/
theorem spatial_line_hessian (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r M : ℝ) : SpatialLineHessian E r M := by
  intro hr hm
  obtain ⟨B, hb, first⟩ := spatial_line_gradient E r M hr hm
  obtain ⟨C, _, second⟩ := spatial_line_gradient E r (max B M) hr (hm.trans (le_max_right _ _))
  refine ⟨max B C, hb.trans (le_max_left _ _), ?_⟩
  intro u x hu
  have inside (z : E) (hz : z ∈ closedBall x r) (y : E) (hy : y ∈ closedBall z r) :
      y ∈ closedBall x (2 * r) := by
    rw [two_mul]
    exact mem_closedBall.mpr ((dist_triangle _ z _).trans
      (add_le_add (mem_closedBall.mp hy) (mem_closedBall.mp hz)))
  have grad (z : E) (hz : z ∈ closedBall x r) : ∀ w : E, ‖w‖ ≤ 1 → |fderiv ℝ u z w| ≤ B := by
    apply first u z
    intro y hy
    obtain ⟨sm, size, lap⟩ := hu y (inside z hz y hy)
    exact ⟨sm.of_le (by simp), size, fun v hv => (lap v hv).1⟩
  have hx := mem_closedBall_self (x := x) hr.le
  refine ⟨fun v hv => (grad x hx v hv).trans (le_max_left _ _), ?_⟩
  intro v w hv hw
  have bound := second (fun y => fderiv ℝ u y w) x (by
    intro z hz
    obtain ⟨sm, _, lap⟩ := hu z (inside x hx z hz)
    refine ⟨(sm.fderiv_right (m := 2) (by simp)).clm_apply contDiffAt_const,
      (grad z hz w hw).trans (le_max_left _ _), ?_⟩
    intro a ha
    rw [trace_diff u z a w sm]
    exact ((lap a ha).2 w hw).trans (le_max_right _ _)) v hv
  have dh := ((hu x (mem_closedBall_self (by positivity))).1.fderiv_right
    (m := 1) (by simp)).differentiableAt_one
  rw [fderiv_clm_apply dh (differentiableAt_const w)] at bound
  exact (show |fderiv ℝ (fderiv ℝ u) x v w| ≤ C by simpa using bound).trans (le_max_right _ _)


end MMPCheck.Projective
end
