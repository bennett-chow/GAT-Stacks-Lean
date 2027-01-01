/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # Detecting the norm of an operator by nearby vectors

An approximate norm maximizer supplies a whole neighborhood of vectors on which
the operator has a lower bound. No compactness or norm attainment is required.
-/

namespace ContinuousLinearMap
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Inside any positive radius, a nonzero continuous linear map has a witness
whose nearby vectors retain a lower bound in units of the same operator norm. -/
theorem exists_robust_norm_witness (T : E →L[ℝ] F) (hT : T ≠ 0)
    {r s : ℝ} (hr : 0 < r) (hs : s < r) :
    ∃ v : E, ‖v‖ < r ∧ ∀ w : E, (s - ‖w - v‖) * ‖T‖ < ‖T w‖ := by
  have hnorm : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have hthreshold : s / r * ‖T‖ < ‖T‖ := by
    exact mul_lt_of_lt_one_left hnorm (div_lt_one hr |>.mpr hs)
  obtain ⟨u, hu, hTu⟩ := T.exists_lt_apply_of_lt_opNorm hthreshold
  have hv : ‖r • u‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  have hTv : s * ‖T‖ < ‖T (r • u)‖ := by
    rw [T.map_smul, norm_smul, Real.norm_of_nonneg hr.le]
    have hh := mul_lt_mul_of_pos_left hTu hr
    have he : r * (s / r * ‖T‖) = s * ‖T‖ := by field_simp
    rwa [he] at hh
  refine ⟨r • u, hv, ?_⟩
  intro w
  have htri := norm_sub_norm_le (T (r • u)) (T w)
  rw [← T.map_sub] at htri
  have hb := T.le_opNorm (r • u - w)
  rw [norm_sub_rev (r • u) w] at hb
  nlinarith

end ContinuousLinearMap
