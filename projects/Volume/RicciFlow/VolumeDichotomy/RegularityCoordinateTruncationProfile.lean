/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # Smooth value saturation for a heat coordinate -/
noncomputable section
open Filter
open scoped Topology ContDiff
namespace RicciFlow.VolumeDichotomy

/-- A globally bounded smooth value truncation, linear to first order near zero. -/
def regularityValueTruncation (m z : ℝ) : ℝ := m * Real.arctan (z / m)

def regularityValueTruncationSlope (m z : ℝ) : ℝ := (1 + (z / m)^2)⁻¹

def regularityValueTruncationSecond (m z : ℝ) : ℝ :=
  -(2 * (z / m) * m⁻¹) / (1 + (z / m)^2)^2

theorem regularityValueTruncation_contDiff (m : ℝ) :
    ContDiff ℝ ∞ (regularityValueTruncation m) :=
  contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.div_const m))

theorem regularityValueTruncation_hasDerivAt {m : ℝ} (hm : 0 < m) (z : ℝ) :
    HasDerivAt (regularityValueTruncation m) (regularityValueTruncationSlope m z) z := by
  change HasDerivAt (fun y => m * Real.arctan (y / m)) _ z
  have h := ((Real.hasDerivAt_arctan (z / m)).comp z
    ((hasDerivAt_id z).div_const m)).const_mul m
  have heq : m * (1 / (1 + (z / m)^2) * (1 / m)) = regularityValueTruncationSlope m z := by
    dsimp [regularityValueTruncationSlope]
    field_simp [hm.ne', (by positivity : 1 + (z / m)^2 ≠ 0)]
  rw [heq] at h
  exact h

theorem regularityValueTruncationSlope_hasDerivAt (m z : ℝ) :
    HasDerivAt (regularityValueTruncationSlope m) (regularityValueTruncationSecond m z) z := by
  change HasDerivAt (fun y => (1 + (y / m)^2)⁻¹) _ z
  have h := ((hasDerivAt_const z (1 : ℝ)).add
    (((hasDerivAt_id z).div_const m).pow 2)).inv (by positivity : 1 + (z / m)^2 ≠ 0)
  convert h using 1 <;> first | rfl | (dsimp [regularityValueTruncationSecond]; ring)

theorem regularityValueTruncationSlope_mem_Icc (m z : ℝ) :
    regularityValueTruncationSlope m z ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [regularityValueTruncationSlope]
  constructor
  · positivity
  · apply (inv_le_one₀ (by positivity : 0 < 1 + (z / m)^2)).mpr
    nlinarith [sq_nonneg (z / m)]

theorem regularityValueTruncationSecond_abs_le {m : ℝ} (hm : 0 < m) (z : ℝ) :
    |regularityValueTruncationSecond m z| ≤ 2 / m := by
  let s := z / m
  have hs : |s| ≤ 1 + s^2 := by
    nlinarith [sq_nonneg (|s| - 1), sq_abs s, sq_nonneg s]
  have hden : 0 < 1 + s^2 := by positivity
  have hs' : |s| ≤ (1 + s^2)^2 := hs.trans (by nlinarith [sq_nonneg s])
  have hm' : 0 ≤ 2 * m⁻¹ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hs' hm'
  change |-(2 * s * m⁻¹) / (1 + s^2)^2| ≤ 2 / m
  rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (inv_pos.mpr hm), abs_of_pos (sq_pos_of_pos hden)]
  apply (div_le_iff₀ (sq_pos_of_pos hden)).mpr
  convert hmul using 1 <;> ring

theorem regularityValueTruncation_abs_le {m : ℝ} (hm : 0 < m) (z : ℝ) :
    |regularityValueTruncation m z| ≤ m * (Real.pi / 2) := by
  rw [regularityValueTruncation, abs_mul, abs_of_pos hm]
  apply mul_le_mul_of_nonneg_left _ hm.le
  exact (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)

theorem regularityValueTruncationSecond_continuous (m : ℝ) :
    Continuous (regularityValueTruncationSecond m) := by
  unfold regularityValueTruncationSecond
  exact (((continuous_const.mul (continuous_id.div_const m)).mul continuous_const).neg).div
    ((continuous_const.add ((continuous_id.div_const m).pow 2)).pow 2)
    (fun _ => by positivity)

end RicciFlow.VolumeDichotomy
