/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The Gram determinant of two columns is a sum of squared `2 × 2` minors

Let `D` be an `n × 2` complex matrix, the differential of a holomorphic chart from a complex
surface into `ℂⁿ`. Its `2 × 2` minors are
`m_{ij} = D_{i0} D_{j1} − D_{j0} D_{i1}`.
The Cauchy–Binet formula in rank two (Lagrange's identity) says

`det (Dᴴ D) = ½ Σ_{i,j} |m_{ij}|² = Σ_{i<j} |m_{ij}|²`.

Hence `det (Dᴴ D)` is real and nonnegative. It is at least `|m_{ij}|²` for any single pair
`i ≠ j`, and at most `n² c / 2` when every `|m_{ij}|² ≤ c`.

This is the step that turns principalized minors into the two-sided Jacobian bound. Put
`P = ∏ z_k^{b_k}` and `J₀ = Re det (Dᴴ D)`. Suppose `m_{ij} = P R_{ij}` with `|R_{ij}| ≤ M`,
and suppose one chosen coefficient `g = R_{pq}` (`p ≠ q`) satisfies `|g| ≥ δ > 0` **uniformly** on
the chart. Then the two inequalities give
`δ² |P|² ≤ J₀ ≤ ½ n² M² |P|²`.
The uniform `δ` must be supplied. For continuous `g` with `g(0) ≠ 0`, shrink the chart until
`|g| ≥ |g(0)|/2`. A continuous nowhere-zero `g` on a compact closed subchart has a positive
minimum. Nonvanishing on an open chart is not enough: on `0 < |z| < 1` the differential of
`(w, z) ↦ (i w + z, z²/2)` has the single minor `i z`, bounded and never zero, but with `P = 1`
there is no positive lower bound. Only the identity Hermitian form is treated here.
-/

namespace RicciFlow.Kahler

open Matrix

/-- The `2 × 2` minor of an `n × 2` matrix in rows `i, j`. -/
def minor2 {n : ℕ} (D : Matrix (Fin n) (Fin 2) ℂ) (i j : Fin n) : ℂ :=
  D i 0 * D j 1 - D j 0 * D i 1

/-- **Cauchy–Binet in rank two.** `det (Dᴴ D) = ½ Σ_{i,j} |m_{ij}|²`. -/
theorem gram_det_eq_sum_minor2 {n : ℕ} (D : Matrix (Fin n) (Fin 2) ℂ) :
    (Dᴴ * D).det = ((∑ i, ∑ j, Complex.normSq (minor2 D i j) / 2 : ℝ) : ℂ) := by
  have hg : ∀ i j, (Complex.normSq (minor2 D i j) : ℂ) =
      (star (D i 0) * D i 0 * (star (D j 1) * D j 1)
        - star (D i 0) * D i 1 * (star (D j 1) * D j 0))
      + (star (D j 0) * D j 0 * (star (D i 1) * D i 1)
        - star (D j 0) * D j 1 * (star (D i 1) * D i 0)) := by
    intro i j
    rw [← Complex.mul_conj]
    simp only [minor2, map_sub, map_mul, Complex.star_def]
    ring
  rw [Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul_sum]
  push_cast
  simp only [hg, Finset.sum_add_distrib, add_div]
  rw [Finset.sum_comm (f := fun i j => (star (D j 0) * D j 0 * (star (D i 1) * D i 1)
        - star (D j 0) * D j 1 * (star (D i 1) * D i 0)) / 2)]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- One minor bounds the Gram determinant from below. -/
theorem normSq_minor2_le_gram_det {n : ℕ} (D : Matrix (Fin n) (Fin 2) ℂ) {i j : Fin n}
    (hij : i ≠ j) : Complex.normSq (minor2 D i j) ≤ (Dᴴ * D).det.re := by
  have hdet := congrArg Complex.re (gram_det_eq_sum_minor2 D)
  rw [Complex.ofReal_re] at hdet
  rw [hdet]
  have hsym : Complex.normSq (minor2 D j i) = Complex.normSq (minor2 D i j) := by
    rw [show minor2 D j i = -minor2 D i j by simp only [minor2]; ring, Complex.normSq_neg]
  have hnn : ∀ k l, 0 ≤ Complex.normSq (minor2 D k l) / 2 := fun k l =>
    div_nonneg (Complex.normSq_nonneg _) zero_le_two
  have h1 := Finset.add_le_sum (f := fun k => ∑ l, Complex.normSq (minor2 D k l) / 2)
    (fun k _ => Finset.sum_nonneg fun l _ => hnn k l) (Finset.mem_univ i) (Finset.mem_univ j) hij
  have h2 : Complex.normSq (minor2 D i j) / 2 ≤ ∑ l, Complex.normSq (minor2 D i l) / 2 :=
    Finset.single_le_sum (f := fun l => Complex.normSq (minor2 D i l) / 2)
      (fun l _ => hnn i l) (Finset.mem_univ j)
  have h3 : Complex.normSq (minor2 D j i) / 2 ≤ ∑ l, Complex.normSq (minor2 D j l) / 2 :=
    Finset.single_le_sum (f := fun l => Complex.normSq (minor2 D j l) / 2)
      (fun l _ => hnn j l) (Finset.mem_univ i)
  linarith

/-- Uniformly bounded minors bound the Gram determinant from above. -/
theorem gram_det_le_of_minor2_le {n : ℕ} (D : Matrix (Fin n) (Fin 2) ℂ) {c : ℝ}
    (hc : ∀ i j, Complex.normSq (minor2 D i j) ≤ c) :
    (Dᴴ * D).det.re ≤ n ^ 2 * c / 2 := by
  have hdet := congrArg Complex.re (gram_det_eq_sum_minor2 D)
  rw [Complex.ofReal_re] at hdet
  rw [hdet]
  calc ∑ i, ∑ j, Complex.normSq (minor2 D i j) / 2 ≤ ∑ _i : Fin n, ∑ _j : Fin n, c / 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by linarith [hc i j]
    _ = n ^ 2 * c / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end RicciFlow.Kahler
