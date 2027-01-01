/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.L2Product
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Directional coordinates from remote points in a metric product

The transverse factor is an arbitrary pseudometric space. A distant point on
a Euclidean axis approximates its directional linear coordinate on every
fixed product ball, with an explicit second-order error.
-/

open WithLp
open scoped InnerProductSpace

namespace WithLp

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [PseudoMetricSpace Y]

omit [InnerProductSpace ℝ E] in
/-- Distances in a product along a fixed Euclidean fiber agree with the
Euclidean distances on that fiber. -/
theorem dist_toLp_same_transverse (a b : E) (y : Y) :
    dist (toLp 2 (a, y)) (toLp 2 (b, y)) = dist a b := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simpa using prod_dist_sq_eq_of_L2 (toLp 2 (a, y)) (toLp 2 (b, y))

/-- The distance of a point to the negative remote pole, normalized at the
origin, approximates its linear coordinate in the unit direction v. -/
theorem abs_remote_distance_sub_projection_le (v : E) (hv : ‖v‖ = 1) (y₀ : Y)
    (z : WithLp 2 (E × Y)) {L R : ℝ} (hL : 0 < L) (hRL : 2 * R ≤ L)
    (hz : dist z (toLp 2 (0, y₀)) ≤ R) :
    |dist z (toLp 2 ((-L) • v, y₀)) - L - ⟪v, z.fst⟫_ℝ| ≤ R ^ 2 / L := by
  let a := dist z (toLp 2 ((-L) • v, y₀))
  let b := dist z (toLp 2 (0, y₀))
  let c := ⟪v, z.fst⟫_ℝ
  have hbn : 0 ≤ b := dist_nonneg
  have hR : 0 ≤ R := hbn.trans hz
  have hcn : |c| ≤ ‖z.fst‖ := by simpa [c, hv] using abs_real_inner_le_norm v z.fst
  have hcb : |c| ≤ b := hcn.trans (by
    simpa only [toLp_fst, dist_zero_right] using dist_fst_le z (toLp 2 (0, y₀)))
  have hcsq : c ^ 2 ≤ b ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg c) hbn).mpr hcb
  have hbsq : b ^ 2 = ‖z.fst‖ ^ 2 + dist z.snd y₀ ^ 2 := by
    simpa only [toLp_fst, toLp_snd, dist_zero_right] using
      prod_dist_sq_eq_of_L2 z (toLp 2 (0, y₀))
  have hasq : a ^ 2 = L ^ 2 + 2 * L * c + b ^ 2 := by
    have h := prod_dist_sq_eq_of_L2 z (toLp 2 ((-L) • v, y₀))
    simp only [toLp_fst, toLp_snd, dist_eq_norm z.fst, norm_sub_sq_real, norm_smul, hv, mul_one,
      real_inner_smul_right, Real.norm_eq_abs, abs_neg, abs_of_pos hL] at h
    rw [real_inner_comm] at h
    dsimp only [a, b, c] at *
    nlinarith only [h, hbsq]
  have han : 0 ≤ a := dist_nonneg
  have hcL : 0 ≤ L + c := by linarith [(abs_le.mp (hcb.trans hz)).1]
  have hge : L + c ≤ a := (sq_le_sq₀ hcL han).mp (by nlinarith)
  have hden : L ≤ a + L + c := by linarith [(abs_le.mp (hcb.trans hz)).1]
  have herr : 0 ≤ a - L - c := by linarith
  change |a - L - c| ≤ R ^ 2 / L
  rw [abs_of_nonneg herr, le_div_iff₀ hL]
  calc
    (a - L - c) * L ≤ (a - L - c) * (a + L + c) := mul_le_mul_of_nonneg_left hden herr
    _ = b ^ 2 - c ^ 2 := by nlinarith
    _ ≤ R ^ 2 := by nlinarith [(sq_le_sq₀ hbn hR).mpr hz, sq_nonneg c]

end WithLp
