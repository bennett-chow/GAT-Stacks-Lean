/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialBowl

/-! # Comparison on the closed right half-disk -/

noncomputable section

open Filter Set Metric
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

open ContinuousLinearMap Complex
open private reflection refl_trace trace_linear bowl bowl_value bowl_smooth bowl_trace
  bowl_gradient from SpatialBowl


private def halfDisk (r : ℝ) := closedBall (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.re}

private theorem half_max (r : ℝ) (hr : 0 < r) (f : ℂ → ℝ)
    (reg : ∀ z ∈ closedBall (0 : ℂ) r, ContDiffAt ℝ 2 f z)
    (lap : ∀ z ∈ closedBall (0 : ℂ) r, 0 < spatialPlaneTrace f z 1)
    (zero : f 0 = 0)
    (edge : ∀ z ∈ halfDisk r, z.re = 0 ∨ ‖z‖ = r → f z ≤ 0) :
    fderiv ℝ f 0 1 ≤ 0 := by
  have hz : (0 : ℂ) ∈ halfDisk r := ⟨mem_closedBall_self hr.le, by simp⟩
  have comp : IsCompact (halfDisk r) := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_re)
  obtain ⟨z, h, max⟩ := comp.exists_isMaxOn ⟨0, hz⟩
    (show ContinuousOn f (halfDisk r) from
      fun w hw => (reg w hw.1).continuousAt.continuousWithinAt)
  have bound : f z ≤ 0 := by
    apply edge z h
    by_contra! ne
    have lt : z ∈ ball (0 : ℂ) r :=
      mem_ball.mpr ((mem_closedBall.mp h.1).lt_of_ne (by simpa using ne.2))
    have pos : 0 < z.re := (show 0 ≤ z.re from h.2).lt_of_ne (Ne.symm ne.1)
    have hm := max.isLocalMax (show halfDisk r ∈ 𝓝 z from inter_mem
      (closedBall_mem_nhds_of_mem lt)
      (continuous_re.continuousAt.eventually (le_mem_nhds pos)))
    have dd := reg z h.1
    have bad := add_nonpos (fderiv_fderiv_apply_self_nonpos_of_isLocalMax hm dd 1)
      (fderiv_fderiv_apply_self_nonpos_of_isLocalMax hm dd Complex.I)
    exact (lap z h.1).not_ge (by simpa [spatialPlaneTrace] using bad)
  have atZero : IsMaxOn f (halfDisk r) 0 := fun _ hw =>
    (max hw).trans (bound.trans_eq zero.symm)
  apply atZero.isLocalMaxOn.hasFDerivWithinAt_nonpos
    ((reg 0 hz.1).differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt
  apply mem_posTangentConeAt_of_frequently_mem
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
    with t ht ht'
  have ht₀ : 0 < t := ht
  refine ⟨mem_closedBall.mpr ?_, ?_⟩
  · simpa [norm_smul, Real.norm_of_nonneg ht₀.le] using (show t < r from ht').le
  · simpa [Complex.real_smul] using ht₀.le

private theorem edge_bound (A B r : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (z : ℂ) (hz : 0 ≤ z.re) (hn : ‖z‖ = r) :
    A * r ^ 2 ≤ bowl A B ((A + B) * r) z := by
  rw [bowl_value, ← hn, ← normSq_eq_norm_sq, normSq_apply]
  have h := mul_nonneg (mul_nonneg (add_nonneg ha hb) hz)
    (sub_nonneg.mpr (re_le_norm z))
  linarith only [h]


end MMPCheck.Projective
end
