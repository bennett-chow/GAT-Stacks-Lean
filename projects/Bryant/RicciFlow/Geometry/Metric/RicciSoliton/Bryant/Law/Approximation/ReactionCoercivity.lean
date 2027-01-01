/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.TransverseReaction

/-! # Scale-explicit reaction estimate

All constants below are dimensionless. The small curvature perturbation and
smallness of the rescaled deviation leave a gap in the weighted norm reaction.
-/

namespace BryantBlueprint

/-- Scalar bookkeeping for the weighted reaction in dimension four. -/
theorem brendle_reaction_coercive {r R N d t C D Q Z E : ℝ}
    (hr : 0 < r) (hN : 0 ≤ N) (hd : 0 ≤ d)
    (hR : r * R ≤ 8 / 5) (hu : r * N ≤ 1 / 64) (hR₂ : r * R ^ 2 ≤ C * t)
    (hδ : r * d ≤ C * t)
    (hcurv : 4 * r * Q ≤ -N ^ 2 + 2 * R ^ 4 + 9 * d ^ 2 + 1024 * (1 / 65536) * N ^ 2)
    (htrans : -(N ^ 3 + R ^ 4 * N) ≤ Z) (hsrc : -(16 * C * t * N) ≤ r ^ 2 * E)
    (hD : D = -2 * Q - 2 / 3 * R * N ^ 2 + Z + E) :
    -(3 / 2) * r ^ 2 * N ^ 2 - 32 * C * t * (r * N) - 13 * C ^ 2 * t ^ 2 ≤ 2 * r ^ 3 * D := by
  have h₁ := mul_le_mul_of_nonneg_left hcurv (sq_nonneg r)
  have h₂ := mul_le_mul_of_nonneg_left htrans (pow_nonneg hr.le 3)
  have h₃ := mul_le_mul_of_nonneg_left hsrc hr.le
  have h₄ := mul_le_mul_of_nonneg_right hR (sq_nonneg (r*N))
  have h₅ := mul_le_mul_of_nonneg_right hu (sq_nonneg (r*N))
  have h₆ := mul_self_le_mul_self (mul_nonneg hr.le (sq_nonneg R)) hR₂
  have h₇ := mul_self_le_mul_self (mul_nonneg hr.le hd) hδ
  have h₈ : (r*R^2)^2 * (r*N) ≤ (C*t)^2 := by
    apply (mul_le_mul_of_nonneg_right (show (r*R^2)^2 ≤ (C*t)^2 by linarith only [h₆])
      (mul_nonneg hr.le hN)).trans
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith only [hu])
  rw [hD]
  nlinarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, sq_nonneg (r*N)]

end BryantBlueprint
