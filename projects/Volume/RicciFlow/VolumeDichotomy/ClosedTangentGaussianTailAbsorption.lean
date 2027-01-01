/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorbing the actual localization tail in the pair bootstrap -/
namespace RicciFlow.VolumeDichotomy

/-- The quantitative bad-pair threshold absorbs the localization tail, leaving
only the actual two-set separation term. The variables `e` and `δ₀` are the
positive Gaussian scale and the dimensional tail coefficient. -/
theorem localized_pair_tail_absorption
    {A T e L δ δ₀ E : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T) (he : 0 < e)
    (hbad : T * e < A) (htail : δ ≤ δ₀ * e ^ 2)
    (hthreshold : 96 * L ^ 2 * δ₀ ≤ T ^ 2)
    (hpair : A ^ 2 ≤ 16 * L ^ 2 * (E + 3 * δ)) :
    A ^ 2 < 32 * L ^ 2 * E := by
  have hbad₂ := (sq_lt_sq₀ (mul_nonneg hT he.le) hA).mpr hbad
  have htail₂ : 96 * L ^ 2 * δ ≤ T ^ 2 * e ^ 2 := by
    calc
      _ ≤ 96 * L ^ 2 * (δ₀ * e ^ 2) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      _ = (96 * L ^ 2 * δ₀) * e ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hthreshold (sq_nonneg e)
  nlinarith only [hbad₂, htail₂, hpair]

/-- At a bad pair each localized column has positive mass. This is what allows
the compact closure minimizer to be chosen, including the zero-separation case. -/
theorem localized_column_mass_pos_of_bad_pair
    {A T e L D δ δ₀ m : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T) (he : 0 < e)
    (hL : 0 ≤ L) (hbad : T * e < A) (htail : δ ≤ δ₀ * e ^ 2)
    (hthreshold : 4 * L * D ^ 2 * δ₀ ≤ T ^ 2)
    (hcolumn : A ^ 2 ≤ 4 * L * D ^ 2 * (m + δ)) : 0 < m := by
  have hbad₂ := (sq_lt_sq₀ (mul_nonneg hT he.le) hA).mpr hbad
  have htail₂ : 4 * L * D ^ 2 * δ ≤ T ^ 2 * e ^ 2 := by
    calc
      _ ≤ 4 * L * D ^ 2 * (δ₀ * e ^ 2) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      _ = (4 * L * D ^ 2 * δ₀) * e ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hthreshold (sq_nonneg e)
  by_contra hm
  have hmm := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 4 * L * D ^ 2 by positivity) (le_of_not_gt hm)
  nlinarith only [hbad₂, htail₂, hcolumn, hmm]

end RicciFlow.VolumeDichotomy
