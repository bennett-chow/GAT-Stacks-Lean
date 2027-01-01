/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.Recognition.Angles
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! The cosine-law radial identity forces the triangle inequality for the recovered angles. -/

noncomputable section

open Set

namespace Metric.ConeDilations

private def polar (r θ : ℝ) : ℂ := ⟨r * Real.cos θ, r * Real.sin θ⟩

private theorem polar_dist_sq (r s α β : ℝ) :
    dist (polar r α) (polar s β) ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (α - β) := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Real.cos_sub]
  simp only [polar, Complex.sub_re, Complex.sub_im]
  nlinarith only [congrArg (fun t : ℝ => r ^ 2 * t) (Real.sin_sq_add_cos_sq α),
    congrArg (fun t : ℝ => s ^ 2 * t) (Real.sin_sq_add_cos_sq β)]

/-- The segment joining these two suitably chosen rays crosses the positive real axis
at its midpoint. This realizes the sum of the two comparison angles exactly. -/
private theorem midpoint_polar_opposite (α β : ℝ) :
    midpoint ℝ (polar (Real.sin β) α) (polar (Real.sin α) (-β)) =
      polar (Real.sin (α + β) / 2) 0 := by
  rw [midpoint_eq_smul_add]
  apply Complex.ext <;>
    simp [polar, Complex.real_smul, Real.sin_add] <;> ring

variable {X : Type*} [MetricSpace X] {o : X}

/-- Realize the two adjacent angles in a Euclidean plane and use the triangle inequality
in X. Dilations supply points at the comparison radii; no curvature hypothesis is needed. -/
theorem unitChordAngle_triangle (P : ConeDilations o) (x y z : sphere o 1) :
    unitChordAngle x z ≤ unitChordAngle x y + unitChordAngle y z := by
  let α := unitChordAngle x y
  let β := unitChordAngle y z
  let θ := unitChordAngle x z
  have hα : 0 ≤ α := Real.arccos_nonneg _
  have hβ : 0 ≤ β := Real.arccos_nonneg _
  have hθ : θ ≤ Real.pi := Real.arccos_le_pi _
  by_cases hsum : Real.pi ≤ α + β
  · exact hθ.trans hsum
  have hπ := lt_of_not_ge hsum
  rcases hα.eq_or_lt with h | hαp
  · have he : x = y := unitChordAngle_eq_zero_iff.mp h.symm
    subst y; simp [unitChordAngle]
  rcases hβ.eq_or_lt with h | hβp
  · have he : y = z := unitChordAngle_eq_zero_iff.mp h.symm
    subst z; simp [unitChordAngle]
  let r := Real.sin β
  let s := Real.sin α
  let t := Real.sin (α + β) / 2
  have hr : 0 < r := Real.sin_pos_of_pos_of_lt_pi hβp (by linarith)
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hαp (by linarith)
  have ht : 0 < t := half_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) hπ)
  let a := polar r α
  let b := polar t 0
  let c := polar s (-β)
  have hm : midpoint ℝ a c = b := midpoint_polar_opposite α β
  have hmid : dist a b + dist b c = dist a c := by
    rw [← hm, dist_comm a, dist_midpoint_left, dist_midpoint_right, Real.norm_ofNat]
    ring
  have hab : dist (P.dilate r hr x.val) (P.dilate t ht y.val) = dist a b := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [P.dist_sq_radial_units, polar_dist_sq, sub_zero]
  have hbc : dist (P.dilate t ht y.val) (P.dilate s hs z.val) = dist b c := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [P.dist_sq_radial_units, polar_dist_sq, zero_sub, neg_neg]
  have hdist : dist (P.dilate r hr x.val) (P.dilate s hs z.val) ≤ dist a c :=
    (dist_triangle _ (P.dilate t ht y.val) _).trans_eq (by rw [hab, hbc, hmid])
  have hsq := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hdist
  rw [P.dist_sq_radial_units, polar_dist_sq, sub_neg_eq_add] at hsq
  have hcos : Real.cos (α + β) ≤ Real.cos θ := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h (show 0 < 2 * r * s by positivity)
    change _ ≤ r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (α + β) at hsq
    change 2 * r * s * Real.cos (unitChordAngle x z) < _ at hh
    linarith only [hsq, hh]
  exact (Real.strictAntiOn_cos.le_iff_ge ⟨add_nonneg hα hβ, hπ.le⟩
    ⟨Real.arccos_nonneg _, hθ⟩).mp hcos

end Metric.ConeDilations
