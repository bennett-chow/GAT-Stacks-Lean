/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Four-dimensional refined Kato estimate for the symbol of a closed and coclosed
two-form. A curvature endomorphism component can be held fixed throughout. -/
open scoped BigOperators
namespace DifferentialGeometry.FourManifold
local notation "I₄" => Fin 4

private def sixSquareSum (f : I₄ → I₄ → ℝ) : ℝ :=
  f 0 1 ^ 2 + f 0 2 ^ 2 + f 0 3 ^ 2 + f 1 2 ^ 2 + f 1 3 ^ 2 + f 2 3 ^ 2

private theorem sum_squares_of_skew (f : I₄ → I₄ → ℝ) (hs : ∀ i j, f i j = -f j i) :
    ∑ i, ∑ j, f i j ^ 2 = 2 * sixSquareSum f := by
  have hz (i : I₄) : f i i = 0 := by linarith [hs i i]
  simp only [Fin.sum_univ_four,hz,ne_eq,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,
    sixSquareSum]
  rw [hs 1 0,hs 2 0,hs 3 0,hs 2 1,hs 3 1,hs 3 2]
  ring

/-- The derivative in the first unit direction has at most 2/3 of the full squared norm.
The exterior and divergence equations are exactly the principal symbols in an orthonormal
four-frame. The same estimate holds for each additional fixed tensor component. -/
theorem three_mul_directional_energy_le_two_mul_total (T : I₄ → I₄ → I₄ → ℝ)
    (hskew : ∀ i a b, T i a b = -T i b a)
    (hclosed : ∀ i a b, T i a b + T a b i + T b i a = 0)
    (hcoclosed : ∀ j, ∑ i, T i i j = 0) :
    3 * (∑ a, ∑ b, T 0 a b ^ 2) ≤ 2 * ∑ i, ∑ a, ∑ b, T i a b ^ 2 := by
  have hz (i a : I₄) : T i a a = 0 := by linarith [hskew i a a]
  have tr (j : I₄) := hcoclosed j
  simp only [Fin.sum_univ_four] at tr
  have h₁ : T 0 0 1 = T 2 1 2 + T 3 1 3 := by
    linarith only [tr 1,hz 1 1,hskew 2 2 1,hskew 3 3 1]
  have h₂ : T 0 0 2 = -T 1 1 2 + T 3 2 3 := by
    linarith only [tr 2,hz 2 2,hskew 3 3 2]
  have h₃ : T 0 0 3 = -T 1 1 3 - T 2 2 3 := by linarith only [tr 3,hz 3 3]
  have hc (i j : I₄) : T 0 i j = T i 0 j - T j 0 i := by
    linarith only [hclosed 0 i j,hskew i j 0]
  simp_rw [fun i => sum_squares_of_skew (T i) (hskew i)]
  rw [Fin.sum_univ_four]
  simp only [sixSquareSum,h₁,h₂,h₃,hc 1 2,hc 1 3,hc 2 3]
  nlinarith only [sq_nonneg (T 2 1 2 - T 3 1 3),sq_nonneg (T 1 1 2 + T 3 2 3),
    sq_nonneg (T 1 1 3 - T 2 2 3),sq_nonneg (T 1 0 2 + T 2 0 1),
    sq_nonneg (T 1 0 3 + T 3 0 1),sq_nonneg (T 2 0 3 + T 3 0 2),
    sq_nonneg (T 1 0 1),sq_nonneg (T 1 2 3),sq_nonneg (T 2 0 2),
    sq_nonneg (T 2 1 3),sq_nonneg (T 3 0 3),sq_nonneg (T 3 1 2)]

end DifferentialGeometry.FourManifold
