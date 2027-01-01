/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The damping in normalized Kähler–Ricci flow

Scalar time differentiation, an absorption inequality, and a finite time
tail estimate. Geometry and uniform estimates are supplied in the text.
-/

namespace RicciFlow.Geometry.KahlerDamping

/-- At a fixed point, d is the value of the spatial Laplacian.
The time derivative can be taken within the interval of existence. -/
-- BEGIN READER heat_factor
theorem heat_factor {f : ℝ → ℝ} {s : Set ℝ} {t d : ℝ}
    (hf : HasDerivWithinAt f (d - 2 * f t) s t) :
    HasDerivWithinAt (fun r => Real.exp (2 * r) * f r) (Real.exp (2 * t) * d) s t := by
  have he := ((hasDerivAt_id' t).const_mul (2 : ℝ)).exp
  convert he.hasDerivWithinAt.mul hf using 1
  ring
-- END READER heat_factor

/-- If the only loss in a linear bound is logarithmic,
a tangent line to the logarithm absorbs half the linear term. -/
-- BEGIN READER trace_bound
theorem trace_bound {x a b c : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b)
    (h : 2 * a * x ≤ c + b * Real.log x) :
    x ≤ (c - b * (1 + Real.log (a / b))) / a := by
  have hpos := div_pos ha hb
  have hl := Real.log_le_sub_one_of_pos (mul_pos hpos hx)
  rw [Real.log_mul hpos.ne' hx.ne'] at hl
  have he : b * (a / b * x) = a * x := by
    rw [← mul_assoc, mul_div_cancel₀ _ hb.ne']
  apply (le_div_iff₀ ha).mpr
  nlinarith only [h, he, mul_le_mul_of_nonneg_left hl hb.le]
-- END READER trace_bound

/-- Integrate a decaying velocity in any real Banach space.
The endpoint hypotheses require only continuity of the path. -/
-- BEGIN READER velocity_tail
theorem velocity_tail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g v : ℝ → E} {t T C : ℝ} (ht : t ≤ T)
    (hg : ContinuousOn g (Set.Icc t T)) (hv : ContinuousOn v (Set.Icc t T))
    (hd : ∀ r ∈ Set.Ioo t T, HasDerivAt g (v r) r)
    (hb : ∀ r ∈ Set.Ioc t T, ‖v r‖ ≤ C * Real.exp (-2 * r)) :
    ‖g T - g t‖ ≤ C / 2 * (Real.exp (-2 * t) - Real.exp (-2 * T)) := by
  have hi : IntervalIntegrable v MeasureTheory.volume t T :=
    (show ContinuousOn v (Set.uIcc t T) by rwa [Set.uIcc_of_le ht]).intervalIntegrable
  have hc : Continuous (fun r : ℝ => C * Real.exp (-2 * r)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id'))
  have hprim (r : ℝ) : HasDerivAt (fun x : ℝ => -C / 2 * Real.exp (-2 * x))
      (C * Real.exp (-2 * r)) r := by
    convert (((hasDerivAt_id' r).const_mul (-2 : ℝ)).exp.const_mul (-C / 2)) using 1
    ring
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg hd hi]
  refine (intervalIntegral.norm_integral_le_of_norm_le ht
    (Filter.Eventually.of_forall hb) (hc.intervalIntegrable t T)).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hprim r)
    (hc.intervalIntegrable t T)]
  exact le_of_eq (by ring)
-- END READER velocity_tail

/-- The coefficient of one factor in the product example solves the
normalized scalar equation. Set a to 3 or 1/3 for the two factors. -/
-- BEGIN READER factor_velocity
theorem factor_velocity (a t : ℝ) :
    HasDerivAt (fun r : ℝ => 1 + (a - 1) * Real.exp (-2 * r))
      (-2 * ((1 + (a - 1) * Real.exp (-2 * t)) - 1)) t := by
  have he := ((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp
  convert (hasDerivAt_const t (1 : ℝ)).add (he.const_mul (a - 1)) using 1
  ring
-- END READER factor_velocity

/-- For progress r = 1 - exp(-2t), the factors are 3 - 2r and
(1 + 2r)/3. The gap from the maximum is exactly a square. -/
-- BEGIN READER volume_gap
theorem volume_gap (r : ℝ) :
    4 / 3 - (3 - 2 * r) * ((1 + 2 * r) / 3) = (2 * r - 1) ^ 2 / 3 := by
  ring
-- END READER volume_gap

end RicciFlow.Geometry.KahlerDamping
