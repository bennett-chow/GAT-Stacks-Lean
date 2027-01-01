/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFiniteTransfer

/-! # A scalar absorption for the squared support test -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Z is the squared test value, X its integral, y the positive
potential and H its negative Laplacian. The additive error
integrates to at most one quarter of the original left side. -/
def nativeSquareSupportContract : Prop :=
  ∀ (n γ D M b r X Z y H : ℝ), 0 < n → 0 < γ → 0 ≤ D → 0 ≤ M → 0 < b →
    0 < r → 0 < X → 0 ≤ Z → 1 ≤ y → D * r ≤ γ / 4 →
    2 * (1 + M) * Real.sqrt b ≤ r ^ n →
    (Z ≠ 0 → γ * (Z / X) ^ (1 / n) ≤ H + D) →
    3 * γ / 4 * Z ≤ r * (Z / y * H) + γ * X / (4 * (1 + M)) * (1 / b + y ^ (2 * n))

private theorem low_test {n M b r X Z y : ℝ} (hn : 0 < n) (hM : 0 ≤ M)
    (hb : 0 < b) (hr : 0 < r) (hX : 0 < X) (hz : 0 ≤ Z) (hy : 0 < y)
    (hcost : 2 * (1 + M) * Real.sqrt b ≤ r ^ n)
    (h : r * (Z / X) ^ (1 / n) ≤ y) :
    Z ≤ X / (4 * (1 + M)) * (1 / b + y ^ (2 * n)) := by
  have hl := Real.rpow_le_rpow (by positivity) h hn.le
  rw [Real.mul_rpow hr.le (by positivity), ← Real.rpow_mul (by positivity : 0 ≤ Z / X),
    one_div_mul_cancel hn.ne', Real.rpow_one] at hl
  have ht := (mul_le_mul_of_nonneg_right hcost (div_nonneg hz hX.le)).trans hl
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have ham : 2 * y ^ n / Real.sqrt b ≤ 1 / b + y ^ (2 * n) := by
    have he := sq_nonneg (1 / Real.sqrt b - y ^ n)
    rw [sub_sq, div_pow, one_pow, Real.sq_sqrt hb.le] at he
    rw [mul_comm (2 : ℝ) n, Real.rpow_mul hy.le, Real.rpow_two]
    rw [show 2 * y ^ n / Real.sqrt b = 2 * (1 / Real.sqrt b) * y ^ n by ring]
    linarith only [he]
  apply le_trans _ (mul_le_mul_of_nonneg_left ham (by positivity))
  field_simp at ht ⊢
  linarith only [ht]

/-- Split the normalized square at the potential scale. Above
the split use the Laplacian gain. Below it pay only the moment.
The bounded negative part costs one quarter everywhere. -/
theorem native_square_support : nativeSquareSupportContract := by
  intro n γ D M b r X Z y H hn hγ hD hM hb hr hX hz hy hsmall hcost h
  have hy' := zero_lt_one.trans_le hy
  by_cases hzero : Z = 0
  · rw [hzero, mul_zero, zero_div, zero_mul, mul_zero, zero_add]
    positivity
  have hh := h hzero
  have hbase : γ * Z ≤ r * (Z / y * (H + D)) +
      γ * X / (4 * (1 + M)) * (1 / b + y ^ (2 * n)) := by
    rcases le_total y (r * (Z / X) ^ (1 / n)) with hhi | hlo
    · have he : γ * y ≤ r * (H + D) := by
        linarith only [mul_le_mul_of_nonneg_left hhi hγ.le, mul_le_mul_of_nonneg_left hh hr.le]
      apply le_add_of_le_of_nonneg _ (by positivity)
      field_simp
      exact he
    have ha : 0 ≤ H + D := le_trans (by positivity) hh
    apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (low_test hn hM hb hr hX hz hy' hcost hlo) hγ.le
  have he : r * (Z / y * D) ≤ γ / 4 * Z := by
    have hi : Z / y ≤ Z := div_le_self hz hy
    linarith only [mul_le_mul_of_nonneg_right hsmall hz,
      mul_le_mul_of_nonneg_left hi (mul_nonneg hr.le hD)]
  linarith only [he, hbase]

end DifferentialGeometry.PDE.RicciFlow
end
