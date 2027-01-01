/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted conversion of the scalar law to ordinary smooth volume.
-/
import ScalarMeasure

/-! # The normalization of the outgoing volume bound

The scalar equation uses the top exterior power. Divide the measure
by n factorial exactly once to obtain the Riemannian volume.
-/

open MeasureTheory
open scoped ENNReal

namespace MMPCheck

/-- Domination on every set, with the original scalar measure and
the exact incoming reference measure. -/
theorem normalized_domination {S : Type*} [MeasurableSpace S]
    (μ Ωplus Ωminus : Measure S) (n : ℕ) (V P : S → ℝ) (D : ℝ)
    (vol : μ.withDensity (fun _ => ENNReal.ofReal (n.factorial : ℝ)) =
      Ωplus.withDensity (fun x => ENNReal.ofReal (Real.exp (V x / 2))))
    (ratio : Ωminus = Ωplus.withDensity (fun x => ENNReal.ofReal (Real.exp (P x))))
    (speed : ∀ x, Real.exp (V x / 2 - P x) ≤ Real.exp D) :
    μ ≤ ENNReal.ofReal (Real.exp D / (n.factorial : ℝ)) • Ωminus := by
  let c : ℝ := n.factorial
  have hc : 0 < c := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h : (ENNReal.ofReal c)⁻¹ • (Ωplus.withDensity
      (fun x => ENNReal.ofReal (Real.exp (V x / 2)))) = μ := by
    rw [← vol, withDensity_const, smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top, one_smul]
  rw [← h, ratio, ← withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne'),
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  refine ae_of_all _ fun x => ?_
  have he : V x / 2 ≤ D + P x := sub_le_iff_le_add.mp (Real.exp_le_exp.mp (speed x))
  change (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal (Real.exp (V x / 2)) ≤
    ENNReal.ofReal (Real.exp D / c) * ENNReal.ofReal (Real.exp (P x))
  rw [← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_mul (inv_pos.mpr hc).le,
    ← ENNReal.ofReal_mul (div_pos (Real.exp_pos D) hc).le, div_mul_eq_mul_div,
    ← Real.exp_add, inv_mul_eq_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr he) hc.le)

end MMPCheck
