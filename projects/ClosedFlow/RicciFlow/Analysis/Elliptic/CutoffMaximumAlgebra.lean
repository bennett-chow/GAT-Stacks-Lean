/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Arithmetic in the local logarithmic gradient maximum argument -/
namespace RicciFlow.Analysis.Elliptic

/-- The drift term is absorbed using the actual squared Cauchy--Schwarz bound.
The dimension parameter is positive and independent of the cutoff. -/
theorem cutoff_drift_young {n A F c : ℝ} (hn : 0 < n) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hc : c ^ 2 ≤ A * F) : -2 * c ≤ F / n + n * A := by
  have hprod : (F / n) * (n * A) = A * F := by field_simp
  have hsq : (-2 * c) ^ 2 ≤ (F / n + n * A) ^ 2 := by
    nlinarith [sq_nonneg (F / n - n * A)]
  exact le_of_sq_le_sq hsq (add_nonneg (div_nonneg hF hn.le) (mul_nonneg hn.le hA))

/-- The complete scalar maximum argument. Its inputs are the product-gradient
identities, the product Laplacian sign, Bochner, and the two actual cutoff
bounds. No Sobolev or gradient conclusion occurs among the inputs. -/
theorem cutoff_log_gradient_bound_of_differential_data
    {n κ A B η W LW Lη c cW cη Gη : ℝ}
    (hn : 0 < n) (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hη : 0 < η) (hη1 : η ≤ 1)
    (hW : 0 ≤ W)
    (hbochner : (2 / n) * W ^ 2 - 2 * κ * W ≤ LW + 2 * cW)
    (hgradf : η * cW + W * c = 0)
    (hgradη : η * cη + W * Gη = 0)
    (hlap : η * LW + W * Lη + 2 * cη ≤ 0)
    (hlower : -B ≤ Lη) (hcut : Gη ≤ A * η) (hcs : c ^ 2 ≤ W * Gη) :
    η * W ≤ n * (2 * κ + B + (n + 2) * A) := by
  by_cases hW0 : W = 0
  · rw [hW0, mul_zero]
    positivity
  have hWp : 0 < W := lt_of_le_of_ne hW (Ne.symm hW0)
  have hcs' : c ^ 2 ≤ A * (η * W) := by
    nlinarith [mul_le_mul_of_nonneg_left hcut hW]
  have hy := cutoff_drift_young hn hA (mul_nonneg hη.le hW) hcs'
  have hb := mul_le_mul_of_nonneg_left hbochner (sq_nonneg η)
  have hl := mul_le_mul_of_nonneg_left hlap hη.le
  have hgF := congrArg (fun z : ℝ => η * z) hgradf
  have hgη := hgradη
  have hLb := mul_le_mul_of_nonneg_left hlower (mul_nonneg hη.le hW)
  have hGb := mul_le_mul_of_nonneg_left hcut (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hW)
  have hRic := mul_le_mul_of_nonneg_left hη1
    (mul_nonneg (by positivity : 0 ≤ 2 * κ) (mul_nonneg hη.le hW))
  have hraw : ((2 / n) * (η * W) - (2 * κ + B + 2 * A - 2 * c)) * (η * W) ≤ 0 := by
    nlinarith [hb, hl, hgF, hgη, hLb, hGb, hRic]
  have hlin : (2 / n) * (η * W) ≤ 2 * κ + B + 2 * A - 2 * c := by
    have hh := nonpos_of_mul_nonpos_left hraw (mul_pos hη hWp)
    linarith
  have heq : (2 / n) * (η * W) = 2 * (η * W / n) := by ring
  rw [heq] at hlin
  have hh : η * W / n ≤ 2 * κ + B + (n + 2) * A := by linarith
  exact (div_le_iff₀ hn).mp hh |>.trans_eq (mul_comm _ _)

end RicciFlow.Analysis.Elliptic
