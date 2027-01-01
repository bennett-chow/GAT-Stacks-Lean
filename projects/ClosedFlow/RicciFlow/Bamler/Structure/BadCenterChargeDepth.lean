/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BadCenterChargeWeightSum

/-! # The dyadic depth below a fixed physical radius

For one stopping radius `ρ`, the dyadic balls of radius `2^j L₀ ρ` are used
while their fivefold inflations stay below a fixed physical radius `Rmax`.
The first excluded index carries a Gaussian weight bounded by
`exp(κL₀²) exp(-κ Rmax²/(100ρ²))`, and this factor is at most a fixed
constant times any prescribed power of `ρ`. Both bounds precede the row.
-/
set_option autoImplicit false
noncomputable section
namespace RicciFlow.Bamler.Structure

/-- A Gaussian in `1/ρ` is dominated by every power of `ρ` on `(0,1]`. -/
theorem exists_exp_neg_div_sq_le_rpow {κ : ℝ} (hκ : 0 < κ) (p : ℝ) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      Real.exp (-κ / ρ ^ 2) ≤ Λ * ρ ^ p := by
  refine ⟨((⌈p⌉₊ + 1).factorial : ℝ) / κ ^ (⌈p⌉₊ + 1), by positivity, ?_⟩
  intro ρ hρ hρ1
  have hy : 1 ≤ ρ⁻¹ := one_le_inv₀ hρ |>.mpr hρ1
  have h := rpow_mul_exp_neg_sq_mul_le (p := p) hκ hy
  have hyp : 0 < ρ⁻¹ := inv_pos.mpr hρ
  have hrp : 0 < ρ ^ p := Real.rpow_pos_of_pos hρ p
  have hinvp : ρ⁻¹ ^ p = (ρ ^ p)⁻¹ := Real.inv_rpow hρ.le p
  have hexp : Real.exp (-κ / ρ ^ 2) = Real.exp (-κ * ρ⁻¹ ^ 2) := by
    congr 1; rw [inv_pow]; ring
  have hE : 0 ≤ Real.exp (-κ * ρ⁻¹ ^ 2) := (Real.exp_pos _).le
  rw [hexp]
  have h' : (ρ ^ p)⁻¹ * Real.exp (-κ * ρ⁻¹ ^ 2) ≤
      ((⌈p⌉₊ + 1).factorial : ℝ) / κ ^ (⌈p⌉₊ + 1) := by
    rw [← hinvp]
    have : ρ⁻¹ ^ p * Real.exp (-κ * ρ⁻¹ ^ 2) ≤
        ρ⁻¹ ^ p * Real.exp (-κ * ρ⁻¹ ^ 2) * ρ⁻¹ :=
      le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg hyp.le p) hE) hy
    exact this.trans h
  calc Real.exp (-κ * ρ⁻¹ ^ 2)
      = ρ ^ p * ((ρ ^ p)⁻¹ * Real.exp (-κ * ρ⁻¹ ^ 2)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hrp.ne', one_mul]
    _ ≤ ρ ^ p * (((⌈p⌉₊ + 1).factorial : ℝ) / κ ^ (⌈p⌉₊ + 1)) :=
        mul_le_mul_of_nonneg_left h' hrp.le
    _ = _ := mul_comm _ _

/-- Choice of the dyadic depth: all used fivefold balls stay below `Rmax`,
and the first excluded weight is Gaussian in `Rmax/ρ`. -/
theorem exists_dyadic_depth {κ L₀ ρ Rmax : ℝ} (hκ : 0 ≤ κ) (hL₀ : 0 < L₀)
    (hρ : 0 < ρ) (hR : 0 < Rmax) :
    ∃ N : ℕ, (∀ j < N, 5 * (2 ^ j * L₀ * ρ) ≤ Rmax) ∧
      dyadicGaussianWeight κ L₀ N ≤
        Real.exp (κ * L₀ ^ 2) * Real.exp (-κ * Rmax ^ 2 / (100 * ρ ^ 2)) := by
  classical
  have hex : ∃ n : ℕ, Rmax < 5 * (2 ^ n * L₀ * ρ) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Rmax / (5 * L₀ * ρ)) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    have hpos : 0 < 5 * L₀ * ρ := by positivity
    rw [div_lt_iff₀ hpos] at hn
    linarith only [hn]
  let N := Nat.find hex
  have hN : Rmax < 5 * (2 ^ N * L₀ * ρ) := Nat.find_spec hex
  refine ⟨N, fun j hj => not_lt.mp (Nat.find_min hex hj), ?_⟩
  have hE1 : 1 ≤ Real.exp (κ * L₀ ^ 2) := Real.one_le_exp (by positivity)
  have hρ2 : 0 < 100 * ρ ^ 2 := by positivity
  cases hNc : N with
  | zero =>
    rw [hNc] at hN
    simp only [dyadicGaussianWeight]
    have hlt : Rmax < 5 * L₀ * ρ := by simpa only [pow_zero, one_mul, mul_assoc] using hN
    have hsq : Rmax ^ 2 ≤ 100 * ρ ^ 2 * L₀ ^ 2 := by
      have h0 : 0 ≤ Rmax := hR.le
      nlinarith only [hlt, h0, hρ, hL₀]
    have hq : κ * Rmax ^ 2 / (100 * ρ ^ 2) ≤ κ * L₀ ^ 2 := by
      rw [div_le_iff₀ hρ2]
      nlinarith only [mul_le_mul_of_nonneg_left hsq hκ]
    rw [← Real.exp_add]
    apply Real.one_le_exp
    have : -κ * Rmax ^ 2 / (100 * ρ ^ 2) = -(κ * Rmax ^ 2 / (100 * ρ ^ 2)) := by ring
    linarith only [hq, this]
  | succ n =>
    rw [hNc] at hN
    simp only [dyadicGaussianWeight]
    have hlt : Rmax < 10 * (2 ^ n * L₀) * ρ := by
      have : 5 * (2 ^ (n + 1) * L₀ * ρ) = 10 * (2 ^ n * L₀) * ρ := by ring
      linarith only [hN, this]
    have hx : 0 < 2 ^ n * L₀ := by positivity
    have hsq : Rmax ^ 2 ≤ 100 * ρ ^ 2 * (2 ^ n * L₀) ^ 2 := by
      nlinarith only [hlt, hR.le, hρ, hx]
    have hq : κ * Rmax ^ 2 / (100 * ρ ^ 2) ≤ κ * (2 ^ n * L₀) ^ 2 := by
      rw [div_le_iff₀ hρ2]
      nlinarith only [mul_le_mul_of_nonneg_left hsq hκ]
    have h1 : Real.exp (-κ * (2 ^ n * L₀) ^ 2) ≤ Real.exp (-κ * Rmax ^ 2 / (100 * ρ ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have : -κ * Rmax ^ 2 / (100 * ρ ^ 2) = -(κ * Rmax ^ 2 / (100 * ρ ^ 2)) := by ring
      linarith only [hq, this]
    exact h1.trans (le_mul_of_one_le_left (Real.exp_pos _).le hE1)

end RicciFlow.Bamler.Structure
