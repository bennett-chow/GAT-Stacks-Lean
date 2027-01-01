import IndexTheory.Analysis.BundleGaussianPolynomial
import Mathlib.Tactic

/-! The actual finite Gaussian polynomial in dimension four, truncated from
order six to order two. No source linearity or coefficient identification
is assumed. This estimate uses only the given coefficient norms. -/
noncomputable section
open DifferentialGeometry.Analysis.HeatEquation
namespace IndexTheory.SpinCIndex.ProGaussianTruncationConsumer

private theorem gaussian_power_four (x : ℝ) : x ^ (-(4 : ℝ) / 2) = (x ^ 2)⁻¹ := by
  rw [show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg_natCast]
  simp only [zpow_neg, zpow_natCast]

private theorem normalized_power_bound {e t : ℝ} (he : 0 ≤ e) (ht : 0 < t)
    (ht1 : t ≤ 1) (n : ℕ) (hn : 3 ≤ n) :
    ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-e / (2*t)) * t^n ≤
      ((4 * Real.pi)^2)⁻¹ * t := by
  have hex : Real.exp (-e / (2*t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) (by positivity))
  have hp : t^n = t^2 * (t * t^(n-3)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  rw [hp, mul_pow, mul_inv_rev]
  have heq : (t^2)⁻¹ * ((4 * Real.pi)^2)⁻¹ * Real.exp (-e / (2*t)) *
      (t^2 * (t * t^(n-3))) =
      ((4 * Real.pi)^2)⁻¹ * t * (Real.exp (-e / (2*t)) * t^(n-3)) := by
    field_simp
  rw [heq]
  apply mul_le_of_le_one_right (by positivity)
  exact (mul_le_of_le_one_right (Real.exp_pos _).le
    (pow_le_one₀ ht.le ht1)).trans hex

/-- Uniform O(t) truncation of the ACTUAL dimension-four Gaussian polynomial.
The coefficient constant precedes time, and phase nonnegativity suffices at
every output, so the statement is stronger than its diagonal specialization. -/
theorem bundleGaussianPolynomial_six_sub_two_bound
    {M : Type*} {V : M → Type*}
    [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
    (e : M → ℝ) (a : ℕ → ∀ x, V x) (y : M) (he : 0 ≤ e y)
    {Cb : ℝ} (hCb : 0 ≤ Cb) (ha : ∀ k : ℕ, 3 ≤ k → k ≤ 6 → ‖a k y‖ ≤ Cb)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖bundleGaussianPolynomial 4 e a 6 t y - bundleGaussianPolynomial 4 e a 2 t y‖ ≤
      (4 * ((4 * Real.pi)^2)⁻¹ * Cb) * t := by
  let f (k : ℕ) : V y := (((4 * Real.pi * t)^2)⁻¹ * Real.exp (-e y / (2*t))) • (t^k • a k y)
  have heq : bundleGaussianPolynomial 4 e a 6 t y - bundleGaussianPolynomial 4 e a 2 t y =
      f 3 + f 4 + f 5 + f 6 := by
    simp only [bundleGaussianPolynomial, gaussian_power_four, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, smul_add, f]
    abel
  have hb (k : ℕ) (hk : 3 ≤ k) (hk6 : k ≤ 6) :
      ‖f k‖ ≤ (((4 * Real.pi)^2)⁻¹ * Cb) * t := by
    rw [show f k = (((4 * Real.pi * t)^2)⁻¹ * Real.exp (-e y / (2*t)) * t^k) • a k y by
      simp only [f, smul_smul]]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (((4 * Real.pi * t)^2)⁻¹ * Real.exp (-e y / (2*t)) * t^k) * Cb :=
        mul_le_mul_of_nonneg_left (ha k hk hk6) (by positivity)
      _ ≤ (((4 * Real.pi)^2)⁻¹ * t) * Cb :=
        mul_le_mul_of_nonneg_right (normalized_power_bound he ht ht1 k hk) hCb
      _ = _ := by ring
  rw [heq]
  have hsum := norm_add_le (f 3 + f 4 + f 5) (f 6)
  have hsum2 := norm_add_le (f 3 + f 4) (f 5)
  have hsum3 := norm_add_le (f 3) (f 4)
  have h3 := hb 3 (by omega) (by omega)
  have h4 := hb 4 (by omega) (by omega)
  have h5 := hb 5 (by omega) (by omega)
  have h6 := hb 6 (by omega) (by omega)
  nlinarith

#check @bundleGaussianPolynomial_six_sub_two_bound
#print axioms bundleGaussianPolynomial_six_sub_two_bound
end IndexTheory.SpinCIndex.ProGaussianTruncationConsumer
