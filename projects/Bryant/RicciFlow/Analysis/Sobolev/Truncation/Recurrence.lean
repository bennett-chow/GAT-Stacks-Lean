/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Scale cancellation in the dyadic volume recurrence -/
noncomputable section
namespace RicciFlow.Analysis.Sobolev

/-- The Sobolev exponent relation cancels the dyadic level scale in the
buffered volume recurrence, with the coefficient retained explicitly. -/
theorem weighted_dyadic_recurrence {s K A B E q θ : ℝ}
    (hs : 0 < s) (hK : 0 ≤ K) (hA : 0 ≤ A) (hq : q - 2 = q * θ)
    (hrec : s ^ 2 * B ≤ (K * A) ^ θ * E) :
    (2 * s) ^ q * B ≤
      2 ^ (q * (1 + θ)) * K ^ θ * ((s / 2) ^ q * A) ^ θ * E := by
  have hsp : s ^ q = s ^ (q * θ) * s ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs]
    congr 1
    norm_num
    linarith
  have htwo : (2 : ℝ) ^ (q * (1 + θ)) = 2 ^ q * 2 ^ (q * θ) := by
    rw [mul_add, mul_one, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hinside : ((s / 2) ^ q * A) ^ θ =
      (s ^ (q * θ) / 2 ^ (q * θ)) * A ^ θ := by
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hA,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ s / 2), Real.div_rpow hs.le (by norm_num)]
  have hid : 2 ^ (q * (1 + θ)) * K ^ θ * ((s / 2) ^ q * A) ^ θ * E =
      (2 ^ q * s ^ (q * θ)) * ((K * A) ^ θ * E) := by
    rw [htwo, hinside, Real.mul_rpow hK hA]
    field_simp
  calc
    _ = (2 ^ q * s ^ (q * θ)) * (s ^ 2 * B) := by
      rw [Real.mul_rpow (by norm_num) hs.le, hsp]
      ring
    _ ≤ (2 ^ q * s ^ (q * θ)) * ((K * A) ^ θ * E) :=
      mul_le_mul_of_nonneg_left hrec
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hs.le _))
    _ = _ := hid.symm

end RicciFlow.Analysis.Sobolev
