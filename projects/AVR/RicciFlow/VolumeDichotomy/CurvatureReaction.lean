/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.Analysis

/-! # Reaction of the smallest normalized sectional eigenvalue in Appendix B -/

namespace RicciFlow.VolumeDichotomy

/-- In sectional normalization the three reactions are twice the cyclic
permutations of a²+bc. At a+b+c=1 the quotient rule gives this half-reaction. -/
theorem normalized_sectional_reaction {a b c : ℝ} (h : a + b + c = 1) :
    a^2+b*c - a*((a^2+b*c)+(b^2+a*c)+(c^2+a*b)) =
      2*a^2-a^3-a+(1+a)*b*c := by
  have hc : c = 1-a-b := by linarith
  rw [hc]
  ring

/-- At a negative minimum of the normalized sectional eigenvalue, the
algebraic reaction is strictly positive, including repeated eigenvalues. -/
theorem normalized_sectional_reaction_pos {a b c : ℝ}
    (hs : a + b + c = 1) (hab : a ≤ b) (hac : a ≤ c) (ha : a < 0) :
    0 < a^2+b*c - a*((a^2+b*c)+(b^2+a*c)+(c^2+a*b)) := by
  rw [normalized_sectional_reaction hs]
  have hc : c = 1-a-b := by linarith
  by_cases h : 0 ≤ 1+a
  · have hbc : a*(1-2*a) ≤ b*c := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hac),
        congrArg (fun z : ℝ => a*z) hc]
    have hcube : 0 < a^2*(1-3*a) := mul_pos (sq_pos_of_neg ha) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hbc h]
  · have hbc : b*c ≤ (1-a)^2/4 := by rw [hc]; nlinarith [sq_nonneg (b-(1-a-b))]
    have hcube : a^3 < 0 := by nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_neg ha) ha]
    nlinarith [mul_le_mul_of_nonpos_left hbc (le_of_lt (lt_of_not_ge h)), sq_nonneg a]

end RicciFlow.VolumeDichotomy
