/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import RicciFlow.Gauge.UnitVectorsBasis

/-! # The `E₈` form is even, unimodular, positive definite and not diagonal over `ℤ`

Let `A = CartanMatrix.E 8` be the Cartan matrix of type `E₈` (Mathlib's `CartanMatrix.E 8`;
the alias `CartanMatrix.E₈` is deprecated), and let `B(x, y) = xᵀ A y` be the integral bilinear
form on `ℤ⁸` with Gram matrix `A`. Its diagonal entries are `2` and its off-diagonal entries are
`0` or `-1`, one `-1` for each edge of the `E₈` Dynkin diagram (`0-2-3-4-5-6-7` and `1-3`):
`B(x, x) = 2 (Σᵢ xᵢ² - x₀x₂ - x₁x₃ - x₂x₃ - x₃x₄ - x₄x₅ - x₅x₆ - x₆x₇)` (`quadForm_eq`).

This file proves:

* `B` is *even*: `B(v, v)` is an even integer for every `v ∈ ℤ⁸` (`even_dotProduct_mulVec`);
* `A`, cast to a real matrix, is *positive definite* (`posDef_map`). The certificate is the
  `LDLᵀ` identity
  `60 B(x, x) = 30 (2x₀ - x₂)² + 30 (2x₁ - x₃)² + 10 (3x₂ - 2x₃)² + 30 (2x₇ - x₆)²`
  `+ 10 (3x₆ - 2x₅)² + 5 (4x₅ - 3x₄)² + 3 (5x₄ - 4x₃)² + 2 x₃²`;
  if the right side vanishes then `x₃ = 0`, and back substitution gives `x = 0`;
* `A` is unimodular, `det A = 1` (Mathlib's `CartanMatrix.E₈_det`);
* hence `B` is not the standard form `I₈` in any coordinates: `Pᵀ A P ≠ 1` for every integer
  matrix `P` (`transpose_mul_mul_ne_one`), since the `(0, 0)` entry of `Pᵀ A P` is
  `B(P e₀, P e₀)`, which is even, while that of `I₈` is `1`;
* Donaldson's last step therefore fails for `E₈`: in no integral basis is `B` diagonal
  (`not_isDiag`). A diagonal definite unimodular form is `±I` by
  `UnitVectorsBasis.eq_one_or_eq_neg_one_of_isDiag`, and both `±1` are odd.

So `E₈` is a definite unimodular form that Donaldson's diagonalization theorem excludes as the
intersection form of a smooth closed oriented 4-manifold, although Freedman's theorem realizes
it topologically. The standard form `I₈` is also unimodular and definite, but odd.

Source: Differential Geometry Stacks Project, gauge theory, `gauge-theory/donaldson/` (section
"theorem", Donaldson's diagonalization theorem) and `gauge-theory/donaldson/elkies.html`
(the standard lattice and its `2n` unit vectors); the section anchor for the `E₈` example was not
confirmed.
-/

open Matrix

namespace RicciFlow.Gauge.E8Form

/-- The quadratic form of `E₈` written out. For `x ∈ R⁸` (any commutative ring `R`, the integer
matrix cast to `R`), `xᵀ A x = 2 (Σᵢ xᵢ² - Σ_{edges ij} xᵢ xⱼ)`, one product per edge of the
Dynkin diagram `0-2-3-4-5-6-7`, `1-3`. -/
theorem quadForm_map_eq {R : Type*} [CommRing R] (x : Fin 8 → R) :
    x ⬝ᵥ (CartanMatrix.E 8).map (Int.cast : ℤ → R) *ᵥ x =
      2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2
        - x 0 * x 2 - x 1 * x 3 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6 - x 6 * x 7) := by
  simp [dotProduct, mulVec, Fin.sum_univ_eight, CartanMatrix.E]
  ring

/-- The quadratic form of `E₈` on the lattice `ℤ⁸`:
`B(v, v) = vᵀ A v = 2 (Σᵢ vᵢ² - Σ_{edges ij} vᵢ vⱼ)`. -/
theorem quadForm_eq (v : Fin 8 → ℤ) :
    v ⬝ᵥ CartanMatrix.E 8 *ᵥ v =
      2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2
        - v 0 * v 2 - v 1 * v 3 - v 2 * v 3 - v 3 * v 4 - v 4 * v 5 - v 5 * v 6 - v 6 * v 7) := by
  simp [dotProduct, mulVec, Fin.sum_univ_eight, CartanMatrix.E]
  ring

/-- The `E₈` form is even: `B(v, v) = vᵀ A v` is an even integer for every `v ∈ ℤ⁸`, because
every diagonal entry of `A` is `2` and `A` is symmetric (`quadForm_eq`). -/
theorem even_dotProduct_mulVec : ∀ v : Fin 8 → ℤ, Even (v ⬝ᵥ CartanMatrix.E 8 *ᵥ v) := by
  intro v
  refine ⟨v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2
    - v 0 * v 2 - v 1 * v 3 - v 2 * v 3 - v 3 * v 4 - v 4 * v 5 - v 5 * v 6 - v 6 * v 7, ?_⟩
  rw [quadForm_eq]
  ring

/-- A real number whose square is zero is zero (used for back substitution in `posDef_map`). -/
theorem eq_zero_of_sq_eq_zero {a : ℝ} (h : a ^ 2 = 0) : a = 0 := pow_eq_zero_iff two_ne_zero |>.mp h

/-- The `E₈` Cartan matrix, cast to `ℝ`, is positive definite. It is symmetric, and for real
`x ≠ 0` the `LDLᵀ` identity of the module docstring writes `60 xᵀ A x` as a sum of squares
with positive weights. If `xᵀ A x ≤ 0`, every square vanishes: `x₃ = 0` from the last one, then
`x₄, x₅, x₆, x₇, x₂, x₁, x₀ = 0` in turn, contradicting `x ≠ 0`. -/
theorem posDef_map : ((CartanMatrix.E 8).map (Int.cast : ℤ → ℝ)).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
  · ext i j
    simp only [conjTranspose_apply, map_apply, star_trivial]
    exact_mod_cast (CartanMatrix.E_isSymm 8).apply i j
  · rw [star_trivial, quadForm_map_eq]
    by_contra hle
    have hle' := not_lt.mp hle
    have key : 60 * (2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2
        + x 7 ^ 2 - x 0 * x 2 - x 1 * x 3 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6
        - x 6 * x 7)) = 30 * (2 * x 0 - x 2) ^ 2 + 30 * (2 * x 1 - x 3) ^ 2
          + 10 * (3 * x 2 - 2 * x 3) ^ 2 + 30 * (2 * x 7 - x 6) ^ 2
          + 10 * (3 * x 6 - 2 * x 5) ^ 2 + 5 * (4 * x 5 - 3 * x 4) ^ 2
          + 3 * (5 * x 4 - 4 * x 3) ^ 2 + 2 * x 3 ^ 2 := by ring
    have s0 := sq_nonneg (2 * x 0 - x 2)
    have s1 := sq_nonneg (2 * x 1 - x 3)
    have s2 := sq_nonneg (3 * x 2 - 2 * x 3)
    have s7 := sq_nonneg (2 * x 7 - x 6)
    have s6 := sq_nonneg (3 * x 6 - 2 * x 5)
    have s5 := sq_nonneg (4 * x 5 - 3 * x 4)
    have s4 := sq_nonneg (5 * x 4 - 4 * x 3)
    have s3 := sq_nonneg (x 3)
    have h3 : x 3 = 0 := eq_zero_of_sq_eq_zero (by linarith)
    have h4 : x 4 = 0 := by
      have := eq_zero_of_sq_eq_zero (a := 5 * x 4 - 4 * x 3) (by linarith)
      linarith
    have h5 : x 5 = 0 := by
      have := eq_zero_of_sq_eq_zero (a := 4 * x 5 - 3 * x 4) (by linarith)
      linarith
    have h6 : x 6 = 0 := by
      have := eq_zero_of_sq_eq_zero (a := 3 * x 6 - 2 * x 5) (by linarith)
      linarith
    have h7 : x 7 = 0 := by
      have := eq_zero_of_sq_eq_zero (a := 2 * x 7 - x 6) (by linarith)
      linarith
    have h2 : x 2 = 0 := by
      have := eq_zero_of_sq_eq_zero (a := 3 * x 2 - 2 * x 3) (by linarith)
      linarith
    have h1 : x 1 = 0 := by
      have := eq_zero_of_sq_eq_zero (a := 2 * x 1 - x 3) (by linarith)
      linarith
    have h0 : x 0 = 0 := by
      have := eq_zero_of_sq_eq_zero (a := 2 * x 0 - x 2) (by linarith)
      linarith
    apply hx
    ext i
    fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]

/-- Change of basis. For an integer matrix `P` (columns: the new basis vectors) and any `A`,
the form of `Pᵀ A P` at `x` is the form of `A` at `P x`:
`xᵀ (Pᵀ A P) x = (P x)ᵀ A (P x)`. -/
theorem dotProduct_transpose_mul_mul {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℤ)
    (x : Fin n → ℤ) : x ⬝ᵥ (P.transpose * A * P) *ᵥ x = (P *ᵥ x) ⬝ᵥ A *ᵥ (P *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- `E₈` is not the standard form in any coordinates: for every integer matrix `P`,
`Pᵀ A P ≠ I₈`. The `(0, 0)` entry `e₀ᵀ (Pᵀ A P) e₀ = B(P e₀, P e₀)` is even
(`even_dotProduct_mulVec`), while `e₀ᵀ I₈ e₀ = 1` is odd. No hypothesis on `P` is needed. -/
theorem transpose_mul_mul_ne_one :
    ∀ P : Matrix (Fin 8) (Fin 8) ℤ, P.transpose * CartanMatrix.E 8 * P ≠ 1 := by
  intro P h
  have he := even_dotProduct_mulVec (P *ᵥ Pi.single 0 1)
  rw [← dotProduct_transpose_mul_mul, h] at he
  simp at he

/-- `E₈` is not diagonal in any integral basis. Let `P` be an integer matrix with
`det P = ±1` (`IsUnit P.det`), so its columns form a `ℤ`-basis, and let `D = Pᵀ A P` be the
Gram matrix in that basis. If `D` were diagonal, then `D` is positive definite on the lattice
(`posDef_map` and injectivity of `P`) and `det D = (det P)² det A = 1`, so `D = ±I` by
Donaldson's last step `UnitVectorsBasis.eq_one_or_eq_neg_one_of_isDiag`; but `D₀₀` is even. -/
theorem not_isDiag : ∀ P : Matrix (Fin 8) (Fin 8) ℤ, IsUnit P.det →
    ¬ Matrix.IsDiag (P.transpose * CartanMatrix.E 8 * P) := by
  intro P hP hD
  have hinj := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det P).mpr hP)
  have hpos : ∀ x : Fin 8 → ℤ, x ≠ 0 →
      0 < x ⬝ᵥ (P.transpose * CartanMatrix.E 8 * P) *ᵥ x := by
    intro x hx
    rw [dotProduct_transpose_mul_mul]
    refine UnitVectorsBasis.pos_of_posDef_map _ posDef_map _ fun h => hx ?_
    exact hinj (by rw [h, mulVec_zero])
  have hdet : IsUnit (P.transpose * CartanMatrix.E 8 * P).det := by
    rw [det_mul, det_mul, det_transpose, CartanMatrix.E₈_det, mul_one]
    exact hP.mul hP
  rcases UnitVectorsBasis.eq_one_or_eq_neg_one_of_isDiag _ hD (Or.inl hpos) hdet with h | h
  · exact transpose_mul_mul_ne_one P h
  · have he := even_dotProduct_mulVec (P *ᵥ Pi.single 0 1)
    rw [← dotProduct_transpose_mul_mul, h] at he
    simp at he

end RicciFlow.Gauge.E8Form
