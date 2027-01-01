/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! # Uniform absorption of a polynomial into geometric growth -/

set_option autoImplicit false
noncomputable section
open Set

namespace RicciFlow.Analysis

/-- A positive explicit constant controlling a polynomial times a decaying
geometric sequence. Its intended domain is 0 < theta < 1. -/
def polynomialGeometricBound (q : ℕ) (θ : ℝ) : ℝ :=
  1 + θ⁻¹ * ∑' i : ℕ, (i : ℝ) ^ q * θ ^ i

theorem polynomialGeometricBound_pos (q : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 < polynomialGeometricBound q θ := by
  have hsum : 0 ≤ ∑' i : ℕ, (i : ℝ) ^ q * θ ^ i :=
    tsum_nonneg (fun i => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hθ _))
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (inv_nonneg.mpr hθ) hsum)

/-- The same constant controls every natural index, including zero. -/
theorem polynomial_mul_geometric_le (q m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ((m : ℝ) + 1) ^ q * θ ^ m ≤ polynomialGeometricBound q θ := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one q
    (show ‖θ‖ < 1 by simpa only [Real.norm_eq_abs, abs_of_pos hθ.1] using hθ.2)
  have hi := hs.le_tsum (m + 1) (fun i _ =>
    mul_nonneg (pow_nonneg (Nat.cast_nonneg i) q) (pow_nonneg hθ.1.le i))
  calc
    ((m : ℝ) + 1) ^ q * θ ^ m = θ⁻¹ * ((m + 1 : ℕ) ^ q * θ ^ (m + 1) : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp [hθ.1.ne']
    _ ≤ θ⁻¹ * ∑' i : ℕ, (i : ℝ) ^ q * θ ^ i :=
      mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hθ.1.le)
    _ ≤ polynomialGeometricBound q θ := by
      unfold polynomialGeometricBound
      linarith

/-- Multiplying a polynomial by a geometric sequence costs only an
arbitrarily small additional geometric factor. -/
theorem polynomial_mul_pow_le (q m : ℕ) {θ G : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hG : 0 ≤ G) :
    ((m : ℝ) + 1) ^ q * G ^ m ≤
      polynomialGeometricBound q θ * (G / θ) ^ m := by
  have hh := mul_le_mul_of_nonneg_right (polynomial_mul_geometric_le q m hθ)
    (pow_nonneg (div_nonneg hG hθ.1.le) m)
  calc
    ((m : ℝ) + 1) ^ q * G ^ m =
        (((m : ℝ) + 1) ^ q * θ ^ m) * (G / θ) ^ m := by
      rw [div_pow]
      field_simp [hθ.1.ne']
    _ ≤ _ := hh

end RicciFlow.Analysis
