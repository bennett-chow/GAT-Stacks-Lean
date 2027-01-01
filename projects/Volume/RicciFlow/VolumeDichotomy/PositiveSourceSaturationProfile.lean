/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Bounded exponential saturation of a nonnegative supersolution -/
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.VolumeDichotomy

/-- The bounded concave saturation used before increasing the spatial cutoff. -/
def positiveSourceSaturation (L z : ℝ) : ℝ := L * (1 - Real.exp (-z / L))

def positiveSourceSaturationSlope (L z : ℝ) : ℝ := Real.exp (-z / L)

theorem positiveSourceSaturationSlope_continuous (L : ℝ) :
    Continuous (positiveSourceSaturationSlope L) :=
  Real.continuous_exp.comp (continuous_id.neg.div_const L)

theorem positiveSourceSaturation_contDiff (L : ℝ) :
    ContDiff ℝ ∞ (positiveSourceSaturation L) :=
  contDiff_const.mul (contDiff_const.sub (Real.contDiff_exp.comp
    (contDiff_id.neg.div_const L)))

theorem positiveSourceSaturationSlope_hasDerivAt (L z : ℝ) :
    HasDerivAt (positiveSourceSaturationSlope L)
      (-(positiveSourceSaturationSlope L z) / L) z := by
  have hd := (Real.hasDerivAt_exp (-z / L)).comp z
    ((hasDerivAt_id z).neg.div_const L)
  convert hd using 1 <;> first | rfl | (dsimp [positiveSourceSaturationSlope]; ring)

theorem positiveSourceSaturation_hasDerivAt {L : ℝ} (hL : 0 < L) (z : ℝ) :
    HasDerivAt (positiveSourceSaturation L) (positiveSourceSaturationSlope L z) z := by
  have hd := ((hasDerivAt_const z (1 : ℝ)).sub
    ((Real.hasDerivAt_exp (-z / L)).comp z ((hasDerivAt_id z).neg.div_const L))).const_mul L
  convert hd using 1
  · rfl
  · dsimp [positiveSourceSaturationSlope]
    field_simp [hL.ne']; ring

theorem positiveSourceSaturationSlope_mem_Ioc {L z : ℝ} (hL : 0 < L) (hz : 0 ≤ z) :
    positiveSourceSaturationSlope L z ∈ Ioc 0 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hL.le)

theorem positiveSourceSaturation_mem_Icc {L z : ℝ} (hL : 0 < L) (hz : 0 ≤ z) :
    positiveSourceSaturation L z ∈ Icc 0 L := by
  have he := positiveSourceSaturationSlope_mem_Ioc hL hz
  constructor
  · exact mul_nonneg hL.le (sub_nonneg.mpr he.2)
  · exact mul_le_of_le_one_right hL.le (by
      change 1 - positiveSourceSaturationSlope L z ≤ 1
      linarith [he.1])

@[simp] theorem positiveSourceSaturation_zero (L : ℝ) : positiveSourceSaturation L 0 = 0 := by
  simp [positiveSourceSaturation]

/-- The exponential saturation lies below its tangent at zero. -/
theorem positiveSourceSaturation_le_input {L : ℝ} (hL : 0 < L) (z : ℝ) :
    positiveSourceSaturation L z ≤ z := by
  have he := Real.add_one_le_exp (-z/L)
  have hb : 1-Real.exp (-z/L) ≤ z/L := by
    simp only [neg_div] at he ⊢
    linarith
  calc
    _ ≤ L*(z/L) := mul_le_mul_of_nonneg_left hb hL.le
    _ = z := by field_simp [hL.ne']

/-- The squared compact cutoff preserves the original terminal upper bound. -/
theorem positiveSourceSaturation_square_cutoff_le_input {L z a : ℝ}
    (hL : 0 < L) (hz : 0 ≤ z) (ha : |a| ≤ 1) :
    a^2 * positiveSourceSaturation L z ≤ z := by
  have hs : a^2 ≤ 1 := by
    have hh := (sq_le_sq₀ (abs_nonneg a) (by norm_num : (0 : ℝ) ≤ 1)).2 ha
    simpa only [sq_abs, one_pow] using hh
  exact (mul_le_of_le_one_left (positiveSourceSaturation_mem_Icc hL hz).1 hs).trans
    (positiveSourceSaturation_le_input hL z)

end RicciFlow.VolumeDichotomy
