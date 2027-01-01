/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ProfileMesh

/-! # What the quadratic support already controls

Reflect about zero and use the convexity inequality at the midpoint.
One quadratic upper support now bounds the error on both sides.
-/

open Set

namespace Real

variable {R r K H η : ℝ} {f : ℝ → ℝ}

/-- An upper support for a convex function gives a two-sided
estimate with the same quadratic coefficient. -/
theorem abs_sub_of_upper_support (hf : ConvexOn ℝ (Icc (-R) R) f)
    (up : ∀ s ∈ Icc (-R) R, f s ≤ f 0 + s * H + (1 + η) * s ^ 2 / 4)
    (hr : r ∈ Icc (-R) R) :
    |f r - f 0 - r * H| ≤ (1 + η) * r ^ 2 / 4 := by
  have neg : -r ∈ Icc (-R) R := ⟨neg_le_neg hr.2, by linarith [hr.1]⟩
  have mid := hf.2 hr neg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_neg, add_neg_cancel] at mid
  exact abs_le.mpr ⟨by linarith [up (-r) neg], by linarith [up r hr]⟩

/-- A bounded family of slopes gives a common center estimate
on the full closed strip. -/
theorem center_of_upper_support (hf : ConvexOn ℝ (Icc (-R) R) f)
    (up : ∀ s ∈ Icc (-R) R, f s ≤ f 0 + s * H + (1 + η) * s ^ 2 / 4)
    (slope : |H| ≤ K) (he : 0 < η) (hr : r ∈ Icc (-R) R) :
    |f r - f 0| ≤ (K + (1 + η) * R / 4) * |r| := by
  have scale := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (abs_le.mpr hr : |r| ≤ R) (abs_nonneg r))
    (by positivity : 0 ≤ 1 + η)
  rw [← sq, sq_abs] at scale
  have h := abs_sub_of_upper_support hf up hr
  have t := abs_add_le (f r - f 0 - r * H) (r * H)
  rw [sub_add_cancel, abs_mul] at t
  linarith [mul_le_mul_of_nonneg_left slope (abs_nonneg r)]

end Real
