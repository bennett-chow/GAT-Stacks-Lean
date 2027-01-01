/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Growth of invertible elements from consecutive multiplicative errors. -/
noncomputable section
namespace Units
variable {R : Type*} [SeminormedRing R] [NormOneClass R]

private theorem norm_le_one_add_of_norm_sub_one_le {a : R} {ε : ℝ}
    (h : ‖a - 1‖ ≤ ε) : ‖a‖ ≤ 1 + ε := by
  calc
    ‖a‖ = ‖(a - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖a - 1‖ + ‖(1 : R)‖ := norm_add_le _ _
    _ ≤ 1 + ε := by rw [norm_one]; linarith

/-- Consecutive multiplicative errors control both a finite sequence of units
and its inverses. The two transition orders are retained for noncommutative rings. -/
theorem norm_and_inv_le_pow_of_transition_bounds (a : ℕ → Rˣ) {N : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hforward : ∀ i < N, ‖(a (i + 1) : R) * (↑((a i)⁻¹) : R) - 1‖ ≤ ε)
    (hbackward : ∀ i < N, ‖(a i : R) * (↑((a (i + 1))⁻¹) : R) - 1‖ ≤ ε)
    (m : ℕ) (hm : m ≤ N) :
    ‖(a m : R)‖ ≤ ‖(a 0 : R)‖ * (1 + ε) ^ m ∧
      ‖(↑((a m)⁻¹) : R)‖ ≤ ‖(↑((a 0)⁻¹) : R)‖ * (1 + ε) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨ha, hb⟩ := ih (by omega)
    have hmn : m < N := by omega
    have hf := norm_le_one_add_of_norm_sub_one_le (hforward m hmn)
    have hg := norm_le_one_add_of_norm_sub_one_le (hbackward m hmn)
    constructor
    · calc
        ‖(a (m + 1) : R)‖ = ‖((a (m + 1) : R) * (↑((a m)⁻¹) : R)) * ↑(a m)‖ := by
          rw [Units.inv_mul_cancel_right]
        _ ≤ ‖(a (m + 1) : R) * (↑((a m)⁻¹) : R)‖ * ‖(a m : R)‖ := norm_mul_le _ _
        _ ≤ (1 + ε) * (‖(a 0 : R)‖ * (1 + ε) ^ m) :=
          mul_le_mul hf ha (norm_nonneg _) (by positivity)
        _ = _ := by rw [pow_succ]; ring
    · calc
        ‖(↑((a (m + 1))⁻¹) : R)‖ =
            ‖(↑((a m)⁻¹) : R) * ((a m : R) * ↑((a (m + 1))⁻¹))‖ := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
        _ ≤ ‖(↑((a m)⁻¹) : R)‖ * ‖(a m : R) * ↑((a (m + 1))⁻¹)‖ := norm_mul_le _ _
        _ ≤ (‖(↑((a 0)⁻¹) : R)‖ * (1 + ε) ^ m) * (1 + ε) :=
          mul_le_mul hb hg (norm_nonneg _) (by positivity)
        _ = _ := by rw [pow_succ, mul_assoc]
end Units

namespace Units
variable {R : Type*} [SeminormedRing R] [NormOneClass R]

/-- Along geometric scales q^m, small consecutive multiplicative errors yield
power growth with exponent ε/log q, for both elements and their inverses. -/
theorem norm_and_inv_le_rpow_of_transition_bounds (a : ℕ → Rˣ) {N : ℕ} {ε q : ℝ}
    (hε : 0 ≤ ε) (hq : 1 < q)
    (hforward : ∀ i < N, ‖(a (i + 1) : R) * (↑((a i)⁻¹) : R) - 1‖ ≤ ε)
    (hbackward : ∀ i < N, ‖(a i : R) * (↑((a (i + 1))⁻¹) : R) - 1‖ ≤ ε)
    (m : ℕ) (hm : m ≤ N) :
    ‖(a m : R)‖ ≤ ‖(a 0 : R)‖ * (q ^ m) ^ (ε / Real.log q) ∧
      ‖(↑((a m)⁻¹) : R)‖ ≤ ‖(↑((a 0)⁻¹) : R)‖ * (q ^ m) ^ (ε / Real.log q) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hlog : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  have hexp : q ^ (ε / Real.log q) = Real.exp ε := by
    rw [Real.rpow_def_of_pos hq0]
    congr 1
    field_simp
  have hpow : (1 + ε) ^ m ≤ (q ^ m) ^ (ε / Real.log q) := by
    calc
      (1 + ε) ^ m ≤ (Real.exp ε) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ε]) m
      _ = (q ^ m) ^ (ε / Real.log q) := by
        rw [← hexp, ← Real.rpow_mul_natCast hq0.le, ← Real.rpow_natCast_mul hq0.le]
        congr 1
        ring
  obtain ⟨ha, hb⟩ := norm_and_inv_le_pow_of_transition_bounds a hε hforward hbackward m hm
  exact ⟨ha.trans (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)),
    hb.trans (mul_le_mul_of_nonneg_left hpow (norm_nonneg _))⟩
end Units
