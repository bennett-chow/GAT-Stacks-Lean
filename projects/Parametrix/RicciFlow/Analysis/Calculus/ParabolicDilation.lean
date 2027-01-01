/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Operator.Prod

/-! # Actual parabolic dilation of spatial, base-time and gap coordinates -/

set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Analysis.Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Space is scaled by square root h and both time coordinates by h. -/
def parabolicDilation (h : ℝ) : ((E × ℝ) × ℝ) →L[ℝ] ((E × ℝ) × ℝ) :=
  (((Real.sqrt h • ContinuousLinearMap.fst ℝ E ℝ).prod
    (h • ContinuousLinearMap.snd ℝ E ℝ)).comp
      (ContinuousLinearMap.fst ℝ (E × ℝ) ℝ)).prod
        (h • ContinuousLinearMap.snd ℝ (E × ℝ) ℝ)

/-- The dilation acts on the original coordinates with their stated weights. -/
theorem parabolicDilation_apply (h : ℝ) (z : (E × ℝ) × ℝ) :
    parabolicDilation h z = ((Real.sqrt h • z.1.1, h * z.1.2), h * z.2) := rfl

/-- The actual inverse coordinate map for positive gap. -/
def parabolicUndilation (h : ℝ) (z : (E × ℝ) × ℝ) : (E × ℝ) × ℝ :=
  (((Real.sqrt h)⁻¹ • z.1.1, z.1.2 / h), z.2 / h)

/-- Positive gap gives a genuine right inverse, including zero spatial coordinates. -/
theorem parabolicDilation_undilation {h : ℝ} (hh : 0 < h) (z : (E × ℝ) × ℝ) :
    parabolicDilation h (parabolicUndilation h z) = z := by
  rw [parabolicDilation_apply]
  simp only [parabolicUndilation, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hh).ne',
    one_smul, mul_div_cancel₀ _ hh.ne', Prod.mk.eta]

/-- A unit-or-smaller positive time gap bounds the full dilation norm by square root h. -/
theorem norm_parabolicDilation_le {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    ‖parabolicDilation (E := E) h‖ ≤ Real.sqrt h := by
  have hs : h ≤ Real.sqrt h := (Real.le_sqrt hh.le hh.le).mpr (by nlinarith)
  apply (parabolicDilation (E := E) h).opNorm_le_bound (Real.sqrt_nonneg h)
  intro z
  rw [parabolicDilation_apply, Prod.norm_def, Prod.norm_def]
  apply max_le
  · apply max_le
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg h)]
      exact mul_le_mul_of_nonneg_left ((norm_fst_le z.1).trans (norm_fst_le z))
        (Real.sqrt_nonneg h)
    · rw [norm_mul, Real.norm_eq_abs, abs_of_pos hh]
      exact mul_le_mul hs ((norm_snd_le z.1).trans (norm_fst_le z))
        (norm_nonneg _) (Real.sqrt_nonneg h)
  · rw [norm_mul, Real.norm_eq_abs, abs_of_pos hh]
    exact mul_le_mul hs (norm_snd_le z) (norm_nonneg _) (Real.sqrt_nonneg h)

/-- Two or more scaled derivative slots compensate a whole inverse time gap. -/
theorem parabolicDilation_pow_le_gap {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1)
    {i : ℕ} (hi : 2 ≤ i) : ‖parabolicDilation (E := E) h‖ ^ i ≤ h := by
  have hs1 : Real.sqrt h ≤ 1 := (Real.sqrt_le_one).mpr h1
  calc
    ‖parabolicDilation (E := E) h‖ ^ i ≤ (Real.sqrt h) ^ i :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_parabolicDilation_le hh h1) i
    _ ≤ (Real.sqrt h) ^ 2 := pow_le_pow_of_le_one (Real.sqrt_nonneg h) hs1 hi
    _ = h := Real.sq_sqrt hh.le

end RicciFlow.Analysis.Calculus
