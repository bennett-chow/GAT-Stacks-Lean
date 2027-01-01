/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Length comparison in a fitted surgery cap

The variables are the values of quadratic forms on one vector. The reference
cylinder has scalar curvature one. The interpolation below uses the constants
in Morgan and Tian, Chapter 13, with K chosen at least one before fixing δ.
The proof keeps the conformal multiplier when estimating the model term.
-/

noncomputable section

namespace RicciFlow.Poincare.FittedCap

/-- Squared norm on the axis of a cylinder with a shortened axial coordinate. -/
def axial (δ : ℝ) : ℝ := 1 - 3 * δ / 4

/-- The multiplier of the squared norm, used here for positive s. -/
def factor (K q δ s : ℝ) : ℝ :=
  Real.exp (-2 * ((2 * K * Real.exp q) * δ * Real.exp (-q / s)))

/-- Interpolate the incoming and model quadratic forms, then apply the
conformal multiplier. The second cutoff freezes that multiplier near the tip. -/
def fit (K q δ s b α β k m : ℝ) : ℝ :=
  (β * factor K q δ s + (1 - β) * factor K q δ b) *
    (α * k + (1 - α) * Real.sqrt (1 - δ) * m)

-- BEGIN READER axial_test
/-- A relative error less than δ can violate the proposed raw metric bound
even on a scalar-one cylinder. The last comparison is between lengths. -/
theorem axial_test {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1 / 2) :
    |axial δ - 1| < δ ∧ 0 < axial δ ∧ axial δ < Real.sqrt (1 - δ) ∧
      Real.sqrt (axial δ) < Real.sqrt (Real.sqrt (1 - δ)) := by
  have ha : 0 < axial δ := by unfold axial; linarith
  have hsq : axial δ ^ 2 < 1 - δ := by
    unfold axial
    nlinarith [mul_le_mul_of_nonneg_left hd' hd.le]
  have hlt := (Real.lt_sqrt ha.le).mpr hsq
  refine ⟨?_, ha, hlt, Real.sqrt_lt_sqrt ha.le hlt⟩
  unfold axial
  rw [abs_lt]
  constructor <;> linarith
-- END READER axial_test

-- BEGIN READER factor_le
/-- Once the model can enter the blend, the conformal change absorbs the
entire error permitted by the neck norm. -/
theorem factor_le {K q δ s : ℝ} (hK : 1 ≤ K) (hq : 0 ≤ q)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 2) (hs : 1 ≤ s) :
    factor K q δ s ≤ 1 - δ := by
  have hs0 : 0 < s := by linarith
  have hq' : 0 ≤ q + -q / s := by
    have := (le_div_iff₀ hs0).mpr
      (show -q * s ≤ -q by nlinarith [mul_le_mul_of_nonneg_left hs hq])
    linarith
  have hf : δ ≤ (2 * K * Real.exp q) * δ * Real.exp (-q / s) := by
    calc
      δ ≤ 2 * K * δ := by nlinarith
      _ ≤ 2 * K * δ * Real.exp (q + -q / s) :=
        le_mul_of_one_le_right (by nlinarith)
          (Real.one_le_exp hq')
      _ = _ := by rw [Real.exp_add]; ring
  calc
    factor K q δ s ≤ Real.exp (-(2 * δ)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ ≤ 1 - δ := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * δ))
        (by linarith : 0 ≤ 1 - δ)
      nlinarith [mul_le_mul_of_nonneg_left hd' hd]
-- END READER factor_le

-- BEGIN READER fit_le
/-- Here h is the cylinder value, k the incoming value and m the model
value after applying the differential of the radial map. -/
theorem fit_le {K q δ s b α β h k m : ℝ} (hK : 1 ≤ K) (hq : 0 ≤ q)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 2) (hs : 1 ≤ s) (hb : s ≤ b)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hm : 0 ≤ m) (hmh : m ≤ h) (herr : |k - h| ≤ δ * h) :
    fit K q δ s b α β k m ≤ k := by
  let P := β * factor K q δ s + (1 - β) * factor K q δ b
  have hP0 : 0 ≤ P := add_nonneg
    (mul_nonneg hβ.1 (Real.exp_pos _).le)
    (mul_nonneg (sub_nonneg.mpr hβ.2) (Real.exp_pos _).le)
  have hP : P ≤ 1 - δ := by
    have h₁ := mul_le_mul_of_nonneg_left (factor_le hK hq hd hd' hs) hβ.1
    have h₂ := mul_le_mul_of_nonneg_left (factor_le hK hq hd hd' (hs.trans hb))
      (sub_nonneg.mpr hβ.2)
    unfold P
    linarith
  have hh : 0 ≤ h := hm.trans hmh
  have hk : (1 - δ) * h ≤ k := by linarith [(abs_le.mp herr).1]
  have hk0 : 0 ≤ k := (mul_nonneg (by linarith) hh).trans hk
  have h₁ : P * k ≤ k := mul_le_of_le_one_left hk0 (by linarith)
  have h₂ : P * (Real.sqrt (1 - δ) * m) ≤ k := by
    have hη : Real.sqrt (1 - δ) ≤ 1 :=
      (Real.sqrt_le_iff).mpr ⟨zero_le_one, by linarith⟩
    exact (mul_le_mul hP ((mul_le_of_le_one_left hm hη).trans hmh)
      (mul_nonneg (Real.sqrt_nonneg _) hm) (by linarith)).trans hk
  calc
    fit K q δ s b α β k m =
        α * (P * k) + (1 - α) * (P * (Real.sqrt (1 - δ) * m)) := by
      change P * _ = _
      ring
    _ ≤ α * k + (1 - α) * k := add_le_add
      (mul_le_mul_of_nonneg_left h₁ hα.1)
      (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hα.2))
    _ = k := by ring
-- END READER fit_le

-- BEGIN READER radial_fit_le
/-- A radial map preserves axial speed in absolute value. Its angular
coefficient is the square of the cap radius, at most two. -/
theorem radial_fit_le {K q δ s b α β k a σ v : ℝ} (hK : 1 ≤ K) (hq : 0 ≤ q)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 2) (hs : 1 ≤ s) (hb : s ≤ b)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ^ 2 ≤ 2) (herr : |k - (σ ^ 2 + 2 * v ^ 2)| ≤ δ * (σ ^ 2 + 2 * v ^ 2)) :
    fit K q δ s b α β k (σ ^ 2 + a ^ 2 * v ^ 2) ≤ k := by
  exact fit_le hK hq hd hd' hs hb hα hβ (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_right ha (sq_nonneg v)) _) herr
-- END READER radial_fit_le

end RicciFlow.Poincare.FittedCap
