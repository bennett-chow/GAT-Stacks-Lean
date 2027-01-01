/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The algebra behind Ni's entropy formula

Source page: `geometric-analysis/harmonic-functions/entropy.html` ("Entropy and the Hessian of the
logarithm"): the items `#nash` and `#entropy-sign` (Nash entropy relative to a Gaussian, and what
is subtracted), `#slope` and `#functional` (`N'` and Ni's entropy `W = (tN)'`), `#proof` (completing
the square around `g/(2t)`), and the section `#pointwise` with the item `#density` (the density `v`
whose `L v` is a square).

Let `u = (4πt)^{-n/2} e^{-h}` be a positive heat solution of mass one, with `n` the dimension and
`t > 0`. The page's identities that are pure algebra or a single integration are:
* **Entropy normalization** (`entropy_sub_gaussian`). With `ν = u dV` a probability measure and
  `h` integrable, `∫ (-log u) dν - (n/2) log(4πet) = ∫ h dν - n/2 = N(t)`.
* **`W = (tN)'`** (`time_times_entropy`). If `N' = I - n/(2t)`, then
  `(tN)' = N + tI - n/2`.
* **The square** (`square_expand`). For any `n × n` matrix `H` (standing for `∇²h` in an
  orthonormal frame) and `t ≠ 0`,
  `-2t |H - g/(2t)|² = -2t |H|² + 2 tr H - n/(2t)`, with `|·|` the Frobenius norm and `g = 1`.
* **`L v`** (`heat_operator_v`). With `A = |∇h|²`, `R = Ric(∇h, ∇h)` and `B = |H|² + R`,
  `(2 tr H - A) - 2tB + A - n/(2t) = -2t |H - g/(2t)|² - 2tR`.
The derivative formulas (`N' = ∫|∇h|²u - n/(2t)`, Bochner, `L Δh = -2B`, the integrations by parts)
and Ni's pointwise inequality are not proved here; the last two items are the algebra that turns
them into the page's square.
-/

namespace RicciFlow.Analysis.NiEntropyAlgebra

/-- **Completing the square around the Gaussian Hessian.** For an `n × n` real matrix `H` and
`t ≠ 0`, `-2t Σᵢⱼ (H - (2t)⁻¹ 1)ᵢⱼ² = -2t Σᵢⱼ Hᵢⱼ² + 2 tr H - n/(2t)`: expanding the square
gives the cross term `-2 (2t)⁻¹ tr H` and the constant `(2t)⁻² n`. -/
theorem square_expand : ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ) (t : ℝ), t ≠ 0 →
    -2 * t * ∑ i, ∑ j, (H - (1 / (2 * t)) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j ^ 2 =
      -2 * t * ∑ i, ∑ j, H i j ^ 2 + 2 * H.trace - n / (2 * t) := by
  intro n H t ht
  have key : ∀ i j, (H - (1 / (2 * t)) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j ^ 2 =
      H i j ^ 2 - 2 * (1 / (2 * t)) * (H i j * (1 : Matrix (Fin n) (Fin n) ℝ) i j) +
        (1 / (2 * t)) ^ 2 * (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [Matrix.one_apply_ne hij]
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ i, ∑ j, H i j * (1 : Matrix (Fin n) (Fin n) ℝ) i j = H.trace := by
    simp [Matrix.trace, Matrix.one_apply]
  have h2 : ∑ i, ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j = n := by
    simp [Matrix.one_apply]
  rw [h1, h2]
  field_simp
  ring

/-- **`L v` is a square.** With `B = Σᵢⱼ Hᵢⱼ² + R`,
`(2 tr H - A) - 2tB + A - n/(2t) = -2t Σᵢⱼ (H - (2t)⁻¹ 1)ᵢⱼ² - 2tR`; the two `A` terms cancel
and `square_expand` does the rest. -/
theorem heat_operator_v : ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ) (A R t : ℝ), t ≠ 0 →
    (2 * H.trace - A) - 2 * t * ((∑ i, ∑ j, H i j ^ 2) + R) + A - n / (2 * t) =
      -2 * t * ∑ i, ∑ j, (H - (1 / (2 * t)) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j ^ 2 -
        2 * t * R := by
  intro n H A R t ht
  rw [square_expand n H t ht]
  ring

/-- **What is subtracted from the entropy.** For a probability measure `ν` (standing for `u dV`),
`t > 0` and integrable `h`, with `u = (4πt)^{-n/2} e^{-h}`:
`∫ -log u dν - (n/2) log(4πet) = ∫ h dν - n/2`. Pointwise `-log u = (n/2) log(4πt) + h`, the
constant integrates to itself, and `log(4πet) = 1 + log(4πt)`. -/
theorem entropy_sub_gaussian : ∀ {X : Type*} [MeasurableSpace X] (ν : MeasureTheory.Measure X)
    [MeasureTheory.IsProbabilityMeasure ν] (n t : ℝ) (h : X → ℝ), 0 < t →
    MeasureTheory.Integrable h ν →
    (∫ x, -Real.log ((4 * Real.pi * t) ^ (-(n / 2)) * Real.exp (-h x)) ∂ν) -
        n / 2 * Real.log (4 * Real.pi * Real.exp 1 * t) =
      (∫ x, h x ∂ν) - n / 2 := by
  intro X _ ν _ n t h ht hh
  have h4 : 0 < 4 * Real.pi * t := by positivity
  have hpt : ∀ x, -Real.log ((4 * Real.pi * t) ^ (-(n / 2)) * Real.exp (-h x)) =
      n / 2 * Real.log (4 * Real.pi * t) + h x := by
    intro x
    rw [Real.log_mul (Real.rpow_pos_of_pos h4 _).ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_rpow h4]
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_add (MeasureTheory.integrable_const _) hh,
    MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
    show 4 * Real.pi * Real.exp 1 * t = Real.exp 1 * (4 * Real.pi * t) by ring,
    Real.log_mul (Real.exp_pos 1).ne' h4.ne', Real.log_exp]
  ring

/-- **Ni's entropy is `(tN)'`.** If `N' = I - n/(2t)` at `t ≠ 0`, then
`(tN)' = N + t(I - n/(2t)) = N + tI - n/2`. -/
theorem time_times_entropy : ∀ (N : ℝ → ℝ) (I n t : ℝ), t ≠ 0 →
    HasDerivAt N (I - n / (2 * t)) t →
      HasDerivAt (fun s => s * N s) (N t + t * I - n / 2) t := by
  intro N I n t ht hN
  have := (hasDerivAt_id' t).mul hN
  convert this using 1
  field_simp
  ring

end RicciFlow.Analysis.NiEntropyAlgebra
