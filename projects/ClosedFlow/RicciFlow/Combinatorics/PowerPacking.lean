/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! # A uniform power bound for integer packing thresholds -/

set_option autoImplicit false
open Set

namespace RicciFlow.Combinatorics

/-- A power-law cardinality bound dominates the rounded packing
threshold uniformly in every exponent k<=n. Zero exponents and zero
coefficient are included; the scale lies in (0,1]. -/
theorem ceil_scaled_power_lt_of_cardinality
    {n k N : ℕ} {C ℓ : ℝ} (hC : 0 ≤ C) (hk : k ≤ n) (hℓ : ℓ ∈ Ioc (0 : ℝ) 1)
    (hcard : 2 * (C + 1) ^ n * (ℓ⁻¹) ^ k ≤ (N : ℝ)) :
    Nat.ceil ((C / ℓ + 1) ^ k) < N := by
  have hbase : 1 ≤ C / ℓ + 1 := by linarith only [div_nonneg hC hℓ.1.le]
  have hratio : C / ℓ + 1 ≤ (C + 1) / ℓ := by
    apply (le_div_iff₀ hℓ.1).mpr
    rw [add_mul, div_mul_cancel₀ _ hℓ.1.ne', one_mul]
    exact add_le_add le_rfl hℓ.2
  have hpow : (C / ℓ + 1) ^ k ≤ (C + 1) ^ k * (ℓ⁻¹) ^ k := by
    simpa only [div_eq_mul_inv, mul_pow] using
      pow_le_pow_left₀ (zero_le_one.trans hbase) hratio k
  have hdim : (C + 1) ^ k ≤ (C + 1) ^ n :=
    pow_le_pow_right₀ (by linarith only [hC]) hk
  have hc : 2 * (C + 1) ^ k * (ℓ⁻¹) ^ k ≤ (N : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdim (by norm_num))
      (pow_nonneg (inv_nonneg.mpr hℓ.1.le) k)).trans hcard
  have hone : 1 ≤ (C / ℓ + 1) ^ k := one_le_pow₀ hbase
  have hceil := Nat.ceil_lt_add_one (pow_nonneg (zero_le_one.trans hbase) k)
  have hh : (Nat.ceil ((C / ℓ + 1) ^ k) : ℝ) < (N : ℝ) := by
    nlinarith only [hceil, hone, hpow, hc]
  exact_mod_cast hh

end RicciFlow.Combinatorics
