/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Integration of the first derivative against the sign of the coordinate. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
/-- The sign function, with an immaterial value at zero, differentiates to twice
Dirac mass when tested against every compact C1 function. -/
theorem integral_stepSign_mul_deriv_eq_neg_twice (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hK : HasCompactSupport φ) :
    (∫ x, (if x ≤ 0 then (-1 : ℝ) else 1) * deriv φ x) = -2 * φ 0 := by
  let s : ℝ → ℝ := fun x => if x ≤ 0 then -1 else 1
  have hs : Measurable s := measurable_const.piecewise measurableSet_Iic measurable_const
  have hdi : Integrable (deriv φ) :=
    (hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hK.deriv
  have hi : Integrable (fun x => s x * deriv φ x) := hdi.bdd_mul (c := 1) hs.aestronglyMeasurable
    (Eventually.of_forall fun x => by dsimp only [s]; split_ifs <;> norm_num)
  have hm : (∫ x in Iic (0 : ℝ), s x * deriv φ x) = -φ 0 := by
    calc
      _ = ∫ x in Iic (0 : ℝ), -(deriv φ x) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro x hx
        simp [s, show x ≤ 0 from hx]
      _ = _ := by rw [integral_neg, hK.integral_Iic_deriv_eq hφ 0]
  have hp : (∫ x in Ioi (0 : ℝ), s x * deriv φ x) = -φ 0 := by
    calc
      _ = ∫ x in Ioi (0 : ℝ), deriv φ x := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        simp [s, not_le_of_gt (show 0 < x from hx)]
      _ = _ := hK.integral_Ioi_deriv_eq hφ 0
  change (∫ x, s x * deriv φ x) = _
  rw [← integral_add_compl measurableSet_Iic hi, compl_Iic, hm, hp]
  ring
