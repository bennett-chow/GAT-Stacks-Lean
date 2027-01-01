/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Variation of the shrinking sphere potential

For a point of original height h, vary the dilation parameter r with time t fixed.
The potential is the difference from the undilated solution. Its parameter
derivative is the new height times the area scale. The proof here concerns
real functions. The chart and metric calculations are given in the book.
-/

namespace RicciFlow.Geometry.RoundProjectiveLine

open Real

/-- The height of a point after the stereographic dilation by exp(-r/2). -/
-- BEGIN READER dilatedHeight
noncomputable def dilatedHeight (h r : ℝ) : ℝ :=
  ((1 + h) * exp r - (1 - h)) / ((1 + h) * exp r + (1 - h))
-- END READER dilatedHeight

/-- The change of Kähler potential, with the additive constant fixed by the equation. -/
-- BEGIN READER potentialChange
noncomputable def potentialChange (t h r : ℝ) : ℝ :=
  (1 - 2 * t) * (2 * log (((1 + h) * exp r + (1 - h)) / 2) - r)
-- END READER potentialChange

/-- The two endpoint heights are allowed, since the two terms cannot vanish together. -/
-- BEGIN READER dilation_denominator_pos
theorem dilation_denominator_pos {h : ℝ} (hh : h ∈ Set.Icc (-1 : ℝ) 1) (r : ℝ) :
    0 < (1 + h) * exp r + (1 - h) := by
  rcases lt_or_eq_of_le hh.1 with low | low
  · have ha : 0 < 1 + h := by linarith
    exact add_pos_of_pos_of_nonneg (mul_pos ha (exp_pos r)) (sub_nonneg.mpr hh.2)
  · rw [← low]
    norm_num
-- END READER dilation_denominator_pos

/-- Differentiate in the dilation parameter at fixed time and original height. -/
-- BEGIN READER hasDerivAt_potentialChange
theorem hasDerivAt_potentialChange (t : ℝ) {h : ℝ} (hh : h ∈ Set.Icc (-1 : ℝ) 1)
    (r : ℝ) : HasDerivAt (potentialChange t h) ((1 - 2 * t) * dilatedHeight h r) r := by
  have he := (hasDerivAt_exp r).const_mul (1 + h)
  have hd := dilation_denominator_pos hh r
  have hp : ((1 + h) * exp r + (1 - h)) / 2 ≠ 0 := by positivity
  have hl := (((he.add_const (1 - h)).div_const 2).log hp).const_mul 2
  have hv := (hl.sub (hasDerivAt_id' r)).const_mul (1 - 2 * t)
  convert hv using 1
  · rfl
  unfold dilatedHeight
  field_simp
  ring
-- END READER hasDerivAt_potentialChange

/-- The variation of the height is one half of one minus its square. -/
-- BEGIN READER hasDerivAt_dilatedHeight
theorem hasDerivAt_dilatedHeight {h : ℝ} (hh : h ∈ Set.Icc (-1 : ℝ) 1)
    (r : ℝ) : HasDerivAt (dilatedHeight h) ((1 - dilatedHeight h r ^ 2) / 2) r := by
  have he := (hasDerivAt_exp r).const_mul (1 + h)
  have hd := dilation_denominator_pos hh r
  have hv := (he.sub_const (1 - h)).div (he.add_const (1 - h)) hd.ne'
  convert hv using 1
  · rfl
  unfold dilatedHeight
  field_simp
  ring
-- END READER hasDerivAt_dilatedHeight

/-- Both parameter derivatives at the undilated solution. -/
-- BEGIN READER potentialChange_variations
theorem potentialChange_variations (t : ℝ) {h : ℝ} (hh : h ∈ Set.Icc (-1 : ℝ) 1) :
    deriv (potentialChange t h) 0 = (1 - 2 * t) * h ∧
    deriv (deriv (potentialChange t h)) 0 = (1 - 2 * t) * ((1 - h ^ 2) / 2) := by
  have hzero : dilatedHeight h 0 = h := by
    unfold dilatedHeight
    rw [exp_zero, mul_one, show 1 + h + (1 - h) = 2 by ring]
    ring
  have hfirst : deriv (potentialChange t h) =
      fun r => (1 - 2 * t) * dilatedHeight h r :=
    funext fun r => (hasDerivAt_potentialChange t hh r).deriv
  constructor
  · simpa only [hzero] using (hasDerivAt_potentialChange t hh 0).deriv
  · rw [hfirst]
    simpa only [hzero] using ((hasDerivAt_dilatedHeight hh 0).const_mul (1 - 2 * t)).deriv
-- END READER potentialChange_variations

end RicciFlow.Geometry.RoundProjectiveLine
