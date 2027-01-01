/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The support-volume energy consequence of Nash -/
noncomputable section
namespace RicciFlow.Analysis.Sobolev

/-- The Nash inequality and the support-volume L1-L2 comparison give a relative
Faber-Krahn energy bound, with its actual volume exponent and coefficient. -/
theorem support_energy_of_nash {A F B K V p : ℝ} (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hK : 0 ≤ K) (hV : 0 ≤ V) (hp : 0 < p)
    (hnash : A ^ (p + 1) ≤ K * F ^ p * B) (hB : B ≤ V * A) :
    A ≤ (K * V) ^ p⁻¹ * F := by
  by_cases hz : A = 0
  · subst A
    positivity
  have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hz)
  have hbound : A ^ p * A ≤ (K * V * F ^ p) * A := by
    calc
      _ = A ^ (p + 1) := (Real.rpow_add_one hz p).symm
      _ ≤ K * F ^ p * B := hnash
      _ ≤ K * F ^ p * (V * A) :=
        mul_le_mul_of_nonneg_left hB (mul_nonneg hK (Real.rpow_nonneg hF _))
      _ = _ := by ring
  have hpow := (mul_le_mul_iff_left₀ hAp).mp hbound
  apply (Real.rpow_le_rpow_iff hA (mul_nonneg (Real.rpow_nonneg (mul_nonneg hK hV) _) hF) hp).1
  rw [Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hK hV) _) hF,
    ← Real.rpow_mul (mul_nonneg hK hV), inv_mul_cancel₀ hp.ne', Real.rpow_one]
  exact hpow
end RicciFlow.Analysis.Sobolev
