import IndexTheory.Donaldson.ThetaNonvanishing

/-!
# The half-shifted theta constant

The definition below is the actual sum over the coset `ℤ + 1/2`.  Mathlib's
`jacobiTheta₂` is a two-variable function, so its relation with this theta
constant is proved explicitly.  Pairing the terms indexed by `n` and `-n-1`
gives a quantitative tail estimate and nonvanishing on a high strip.
-/

namespace IndexTheory.Donaldson
open Complex
open scoped UpperHalfPlane

/-- The theta series of the coset `ℤ + 1/2`. -/
noncomputable def halfShiftedTheta (τ : ℂ) : ℂ :=
  ∑' n : ℤ, exp (Real.pi * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)

theorem halfShiftedTheta_term_eq (n : ℤ) (τ : ℂ) :
    exp (Real.pi * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) =
      exp (Real.pi * I * τ / 4) * jacobiTheta₂_term n (τ / 2) τ := by
  rw [jacobiTheta₂_term, ← exp_add]
  congr 1
  ring

/-- Absolute convergence follows from the established two-variable Gaussian
series, after completing the square. -/
theorem summable_halfShiftedTheta {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : ℤ => exp (Real.pi * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)) := by
  simpa only [halfShiftedTheta_term_eq] using
    ((summable_jacobiTheta₂_term_iff (τ / 2) τ).mpr hτ).mul_left
      (exp (Real.pi * I * τ / 4))

/-- Explicit absolute convergence of the integer-indexed half-shift series. -/
theorem summable_norm_halfShiftedTheta {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : ℤ => ‖exp (Real.pi * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)‖) :=
  (summable_halfShiftedTheta hτ).norm

theorem halfShiftedTheta_eq_jacobiTheta₂ (τ : ℂ) :
    halfShiftedTheta τ = exp (Real.pi * I * τ / 4) * jacobiTheta₂ (τ / 2) τ := by
  simp only [halfShiftedTheta, halfShiftedTheta_term_eq, jacobiTheta₂, tsum_mul_left]

/-- Pair each nonnegative integer with its distinct partner `-n-1`. -/
theorem hasSum_nat_halfShiftedTheta {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ => exp (Real.pi * I * ((n : ℂ) + 1 / 2) ^ 2 * τ))
      (halfShiftedTheta τ / 2) := by
  have hp := (summable_halfShiftedTheta hτ).hasSum.nat_add_neg_add_one
  have heq (n : ℕ) :
      exp (Real.pi * I * (((-(↑n + 1) : ℤ) : ℂ) + 1 / 2) ^ 2 * τ) =
        exp (Real.pi * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) := by
    push_cast
    congr 1
    ring
  simp only [heq, Int.cast_natCast, ← mul_two] at hp
  convert hp.div_const 2 using 1
  · simp only [mul_div_cancel_right₀ _ (two_ne_zero' ℂ)]
  · rfl

/-- Normalized half-shift series, with its first term separated. -/
theorem halfShiftedTheta_eq_tsum_nat {τ : ℂ} (hτ : 0 < τ.im) :
    halfShiftedTheta τ = 2 * exp (Real.pi * I * τ / 4) *
      (1 + ∑' n : ℕ, exp (Real.pi * I * ((n : ℂ) + 1) * ((n : ℂ) + 2) * τ)) := by
  have hs := hasSum_nat_halfShiftedTheta hτ
  rw [← hasSum_nat_add_iff' 1] at hs
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add] at hs
  have ht (n : ℕ) :
      exp (Real.pi * I * ((↑(n + 1) : ℂ) + 1 / 2) ^ 2 * τ) =
        exp (Real.pi * I * τ / 4) *
          exp (Real.pi * I * ((n : ℂ) + 1) * ((n : ℂ) + 2) * τ) := by
    rw [← exp_add]
    push_cast
    congr 1
    ring
  have hzero : exp (Real.pi * I * (1 / 2 : ℂ) ^ 2 * τ) =
      exp (Real.pi * I * τ / 4) := by congr 1; ring
  simp only [ht, hzero] at hs
  have he := hs.tsum_eq
  rw [tsum_mul_left] at he
  linear_combination -2 * he

/-- Every term after the leading pair is dominated by a geometric sequence
with ratio `exp (-2π Im τ)`. -/
theorem norm_halfShiftedTheta_tail_term_le {τ : ℂ} (hτ : 0 < τ.im) (n : ℕ) :
    ‖exp (Real.pi * I * ((n : ℂ) + 1) * ((n : ℂ) + 2) * τ)‖ ≤
      Real.exp (-2 * Real.pi * τ.im) ^ (n + 1) := by
  rw [norm_exp]
  have hre : (Real.pi * I * ((n : ℂ) + 1) * ((n : ℂ) + 2) * τ).re =
      -Real.pi * τ.im * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [hre, ← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  have hp : 0 < Real.pi * τ.im := mul_pos Real.pi_pos hτ
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_nonneg hp.le (mul_nonneg hn (by positivity : (0 : ℝ) ≤ n + 1))]

/-- A normalized tail estimate.  Since `exp(-2πy) = exp(-πy)^2`, this is the
bound `q²/(1-q²)` used in the blueprint. -/
theorem norm_halfShiftedTheta_tail_le {τ : ℂ} (hτ : 0 < τ.im) :
    ‖∑' n : ℕ, exp (Real.pi * I * ((n : ℂ) + 1) * ((n : ℂ) + 2) * τ)‖ ≤
      Real.exp (-2 * Real.pi * τ.im) / (1 - Real.exp (-2 * Real.pi * τ.im)) := by
  have hr0 : 0 < Real.exp (-2 * Real.pi * τ.im) := Real.exp_pos _
  have hr1 : Real.exp (-2 * Real.pi * τ.im) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith [mul_pos Real.pi_pos hτ]
  have hg : HasSum (fun n : ℕ => Real.exp (-2 * Real.pi * τ.im) ^ (n + 1))
      (Real.exp (-2 * Real.pi * τ.im) / (1 - Real.exp (-2 * Real.pi * τ.im))) := by
    simp_rw [pow_succ', div_eq_mul_inv, hasSum_mul_left_iff (Real.exp_ne_zero _)]
    exact hasSum_geometric_of_lt_one hr0.le hr1
  have hs : Summable (fun n : ℕ =>
      ‖exp (Real.pi * I * ((n : ℂ) + 1) * ((n : ℂ) + 2) * τ)‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (norm_halfShiftedTheta_tail_term_le hτ)
      hg.summable
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_mono hg.summable (norm_halfShiftedTheta_tail_term_le hτ)).trans_eq hg.tsum_eq)

/-- The same estimate written with the nome modulus `q = exp(-π Im τ)`. -/
theorem norm_halfShiftedTheta_tail_le_q_sq {τ : ℂ} (hτ : 0 < τ.im) :
    ‖∑' n : ℕ, exp (Real.pi * I * ((n : ℂ) + 1) * ((n : ℂ) + 2) * τ)‖ ≤
      Real.exp (-Real.pi * τ.im) ^ 2 / (1 - Real.exp (-Real.pi * τ.im) ^ 2) := by
  have he : Real.exp (-2 * Real.pi * τ.im) = Real.exp (-Real.pi * τ.im) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  simpa only [he] using norm_halfShiftedTheta_tail_le hτ

/-- Dividing by the exact leading pair produces a function close to one,
uniformly in the real part of `τ`. -/
theorem norm_halfShiftedTheta_normalized_sub_one_le {τ : ℂ} (hτ : 0 < τ.im) :
    ‖halfShiftedTheta τ / (2 * exp (Real.pi * I * τ / 4)) - 1‖ ≤
      Real.exp (-2 * Real.pi * τ.im) / (1 - Real.exp (-2 * Real.pi * τ.im)) := by
  rw [halfShiftedTheta_eq_tsum_nat hτ,
    mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) (exp_ne_zero _)),
    add_sub_cancel_left]
  exact norm_halfShiftedTheta_tail_le hτ

/-- An explicit lower bound for the normalized denominator, independent of
the real part of `τ`.  This is stronger than pointwise nonvanishing. -/
theorem half_le_norm_halfShiftedTheta_normalized {τ : ℂ} (hτ : 1 / 2 ≤ τ.im) :
    1 / 2 ≤ ‖halfShiftedTheta τ / (2 * exp (Real.pi * I * τ / 4))‖ := by
  have him : 0 < τ.im := by linarith
  have hr : Real.exp (-2 * Real.pi * τ.im) < 1 / 3 := by
    have he : 3 < Real.exp (2 * Real.pi * τ.im) := by
      have := Real.add_one_le_exp (2 * Real.pi * τ.im)
      nlinarith [Real.pi_gt_three]
    rw [show -2 * Real.pi * τ.im = -(2 * Real.pi * τ.im) by ring, Real.exp_neg]
    simpa only [one_div] using
      (inv_lt_inv₀ (Real.exp_pos (2 * Real.pi * τ.im)) (by norm_num : (0 : ℝ) < 3)).mpr he
  have hb : Real.exp (-2 * Real.pi * τ.im) /
      (1 - Real.exp (-2 * Real.pi * τ.im)) < 1 / 2 := by
    rw [div_lt_iff₀ (by linarith : 0 < 1 - Real.exp (-2 * Real.pi * τ.im))]
    linarith
  have hn := (norm_halfShiftedTheta_normalized_sub_one_le him).trans_lt hb
  have ht := norm_sub_le (halfShiftedTheta τ / (2 * exp (Real.pi * I * τ / 4)))
    (halfShiftedTheta τ / (2 * exp (Real.pi * I * τ / 4)) - 1)
  rw [sub_sub_cancel, norm_one] at ht
  linarith

/-- Uniform lower bound with the exact Gaussian rate at the half-shift cusp.
It includes every horizontal position and every height at least `1/2`. -/
theorem exp_le_norm_halfShiftedTheta {τ : ℂ} (hτ : 1 / 2 ≤ τ.im) :
    Real.exp (-Real.pi * τ.im / 4) ≤ ‖halfShiftedTheta τ‖ := by
  have hn := half_le_norm_halfShiftedTheta_normalized hτ
  have hl : ‖(2 : ℂ) * exp (Real.pi * I * τ / 4)‖ =
      2 * Real.exp (-Real.pi * τ.im / 4) := by
    rw [norm_mul, Complex.norm_two, norm_exp]
    congr 2
    simp [Complex.mul_re, Complex.mul_im]
  rw [norm_div, hl] at hn
  have hh := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2)
    (Real.exp_pos (-Real.pi * τ.im / 4)))).mp hn
  linarith

/-- A bound on every inverse power of the normalized denominator, ready for
the rank-dependent shadow quotient. -/
theorem norm_halfShiftedTheta_normalized_inv_pow_le {τ : ℂ}
    (hτ : 1 / 2 ≤ τ.im) (n : ℕ) :
    ‖(halfShiftedTheta τ / (2 * exp (Real.pi * I * τ / 4)))⁻¹ ^ n‖ ≤ 2 ^ n := by
  rw [norm_pow, norm_inv]
  apply pow_le_pow_left₀ (by positivity)
  have hn := half_le_norm_halfShiftedTheta_normalized hτ
  calc
    ‖halfShiftedTheta τ / (2 * exp (Real.pi * I * τ / 4))‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hn
    _ = 2 := by norm_num

/-- The leading pair cannot be cancelled by the normalized tail in this strip. -/
theorem halfShiftedTheta_ne_zero_of_half_le_im {τ : ℂ} (hτ : 1 / 2 ≤ τ.im) :
    halfShiftedTheta τ ≠ 0 := by
  have him : 0 < τ.im := by linarith
  have hr : Real.exp (-2 * Real.pi * τ.im) < 1 / 2 := by
    have he : 2 < Real.exp (2 * Real.pi * τ.im) := by
      have := Real.add_one_le_exp (2 * Real.pi * τ.im)
      nlinarith [Real.pi_gt_three]
    rw [show -2 * Real.pi * τ.im = -(2 * Real.pi * τ.im) by ring, Real.exp_neg]
    simpa only [one_div] using
      (inv_lt_inv₀ (Real.exp_pos (2 * Real.pi * τ.im)) (by norm_num : (0 : ℝ) < 2)).mpr he
  have hb : Real.exp (-2 * Real.pi * τ.im) /
      (1 - Real.exp (-2 * Real.pi * τ.im)) < 1 := by
    rw [div_lt_one (by linarith : 0 < 1 - Real.exp (-2 * Real.pi * τ.im))]
    linarith
  have hn := (norm_halfShiftedTheta_tail_le him).trans_lt hb
  rw [halfShiftedTheta_eq_tsum_nat him]
  apply mul_ne_zero (mul_ne_zero (by norm_num) (exp_ne_zero _))
  intro hz
  have he : (∑' n : ℕ, exp (Real.pi * I * ((n : ℂ) + 1) * ((n : ℂ) + 2) * τ)) = -1 := by
    linear_combination hz
  simp [he] at hn

end IndexTheory.Donaldson
