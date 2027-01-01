/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashPolynomial

/-! # Numerical constants for the source entropy-normalized bounds

Theorem 7.1 allows enlargement of its dimensional constants. These explicit
choices satisfy the source's continuity and greater-than-one convention.
The polynomial choice is greater than one on the actual scalar lifespan
range `u < n/2`; that assertion would be false on the entire range `u < n`.
No geometric datum occurs in any definition.
-/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Bamler.HeatKernelBootstrap

/-- A continuous general coefficient obeying the source large-constant convention. -/
def sourceKernelBound (n : ℕ) (u : ℝ) : ℝ :=
  max 2 (kernelBound n (max 0 (-u)))

theorem kernelBound_le_sourceKernelBound (n : ℕ) (u : ℝ) :
    kernelBound n (max 0 (-u)) ≤ sourceKernelBound n u := le_max_right _ _

theorem one_lt_sourceKernelBound (n : ℕ) (u : ℝ) :
    1 < sourceKernelBound n u := lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem continuous_sourceKernelBound {n : ℕ} (hn : 0 < n) :
    Continuous (sourceKernelBound n) :=
  continuous_const.max (Entropy.continuous_entropy_kernel_coefficient hn)

/-- A dimensional enlargement retaining the exact polynomial form. -/
def sourcePolynomialKernelBound (n : ℕ) : ℝ :=
  max 2 (max (polynomialKernelBound n) (2 * (2 / (n : ℝ)) ^ ((n : ℝ) / 2)))

theorem polynomialKernelBound_le_sourcePolynomialKernelBound (n : ℕ) :
    polynomialKernelBound n ≤ sourcePolynomialKernelBound n :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem one_lt_sourcePolynomialKernelBound (n : ℕ) :
    1 < sourcePolynomialKernelBound n :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem continuous_source_polynomial_coefficient (n : ℕ) :
    Continuous (fun u : ℝ => sourcePolynomialKernelBound n *
      ((n : ℝ) - u) ^ ((n : ℝ) / 2)) :=
  continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp
    (continuous_const.sub continuous_id))

/-- On the geometrically forced scalar lifespan range the polynomial
coefficient also satisfies the source large-constant convention. -/
theorem one_lt_source_polynomial_coefficient {n : ℕ} (hn : 0 < n)
    {u : ℝ} (hu : u < (n : ℝ) / 2) :
    1 < sourcePolynomialKernelBound n * ((n : ℝ) - u) ^ ((n : ℝ) / 2) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbase : 0 ≤ (n : ℝ) - u := by linarith
  have htwo : 2 * (2 / (n : ℝ)) ^ ((n : ℝ) / 2) ≤ sourcePolynomialKernelBound n :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hinv : (2 / (n : ℝ)) * ((n : ℝ) / 2) = 1 := by field_simp
  have hprod : (2 / (n : ℝ)) ^ ((n : ℝ) / 2) *
      ((n : ℝ) / 2) ^ ((n : ℝ) / 2) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity), hinv, Real.one_rpow]
  have hp : ((n : ℝ) / 2) ^ ((n : ℝ) / 2) ≤
      ((n : ℝ) - u) ^ ((n : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hlarge : 2 ≤ sourcePolynomialKernelBound n *
      ((n : ℝ) - u) ^ ((n : ℝ) / 2) := by
    calc
      2 = (2 * (2 / (n : ℝ)) ^ ((n : ℝ) / 2)) *
          ((n : ℝ) / 2) ^ ((n : ℝ) / 2) := by rw [mul_assoc, hprod, mul_one]
      _ ≤ (2 * (2 / (n : ℝ)) ^ ((n : ℝ) / 2)) *
          ((n : ℝ) - u) ^ ((n : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hbase _)
  linarith

end RicciFlow.Bamler.HeatKernelBootstrap
