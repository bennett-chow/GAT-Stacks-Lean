/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The Fubini–Study volume of an affine chart is `πⁿ / n!`

Source: DG Stacks, `kahler-potentials.html#projective-space` (the Fubini–Study potential
`log(1 + |z|²)` on an affine chart `ℂⁿ` of `ℂℙⁿ`).

By `RicciFlow.Complex.FubiniStudy.hessian_det`, the complex Hessian `H` of `log(1 + |z|²)`
has determinant `det H = (1 + |z|²)^{-(n+1)}`. This file computes its integral against Lebesgue
measure `λ` on `ℂⁿ ≅ ℝ²ⁿ` (the Haar measure giving an orthonormal real basis volume `1`):

`∫_{ℂⁿ} (1 + |z|²)^{-(n+1)} dλ(z) = πⁿ / n!`.

Proof (polar coordinates). For a radial integrand `f(|z|)` on the real space `ℝ²ⁿ`,
`∫ f(|z|) dλ = 2n · λ(B) · ∫₀^∞ r^{2n-1} f(r) dr`, where `λ(B) = πⁿ / n!` is the volume of the
unit ball. The radial integral is `∫₀^∞ r^{2n-1} (1 + r²)^{-(n+1)} dr = 1/(2n)`, because
`g(r) = (r² / (1 + r²))ⁿ / (2n)` has derivative `r^{2n-1} (1 + r²)^{-(n+1)}`
(the bracket `(1 + r²) − r² = 1` appears in the quotient rule), `g(0) = 0`, `g(∞) = 1/(2n)`.
Hence the integral is `2n · (πⁿ / n!) · 1/(2n) = πⁿ / n!`. For `n = 1` this is `π`, the area
of the round sphere of radius `1/2` (the metric `|dz|² / (1 + |z|²)²`).

The density `det H` corresponds to the volume form `ωⁿ / n!` of `ω = i ∂∂̄ log(1 + |z|²)` up to
the normalization of `i dz ∧ dz̄` versus `2 dx ∧ dy`; this file only proves the integral of the
explicit density.
-/

namespace RicciFlow.Complex.FubiniStudy

open MeasureTheory Filter Topology

/-- **Radial integral.** For `n ≥ 1`,
`∫₀^∞ r^{2n-1} (1 + r²)^{-(n+1)} dr = 1/(2n)`.
The antiderivative is `g(r) = (r² / (1 + r²))ⁿ / (2n)`: its derivative is
`(r²/(1+r²))^{n-1} · r / (1 + r²)² = r^{2n-1} / (1 + r²)^{n+1}`, which is nonnegative, so the
improper integral equals `lim_{r→∞} g(r) − g(0) = 1/(2n) − 0`. The hypothesis `0 < n` gives
`g(0) = 0` and makes `2n − 1` an honest exponent. -/
theorem integral_Ioi_pow_mul_inv_one_add_sq_pow {n : ℕ} (hn : 0 < n) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * n - 1) * ((1 + r ^ 2) ^ (n + 1))⁻¹ = 1 / (2 * n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [h2m]
  have key := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0)
    (g := fun r : ℝ => (r ^ 2 / (1 + r ^ 2)) ^ (m + 1) / (2 * ((m + 1 : ℕ) : ℝ)))
    (g' := fun r : ℝ => r ^ (2 * m + 1) * ((1 + r ^ 2) ^ (m + 1 + 1))⁻¹)
    (l := 1 / (2 * ((m + 1 : ℕ) : ℝ))) ?deriv ?pos ?lim
  · simpa using key
  case deriv =>
    intro x _
    have h1 : 0 < 1 + x ^ 2 := by positivity
    have := (((hasDerivAt_pow 2 x).div ((hasDerivAt_pow 2 x).const_add 1) h1.ne').pow
      (m + 1)).div_const (2 * ((m + 1 : ℕ) : ℝ))
    convert this using 1
    simp only [Pi.div_apply, Nat.add_sub_cancel, div_pow]
    push_cast
    field_simp
    ring
  case pos =>
    intro x hx
    have : 0 < x := hx
    positivity
  case lim =>
    have h0 : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)
    have h2 : Tendsto (fun r : ℝ => 1 - (1 + r ^ 2)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp h0)
    rw [sub_zero] at h2
    have h3 : Tendsto (fun r : ℝ => r ^ 2 / (1 + r ^ 2)) atTop (𝓝 1) := by
      refine h2.congr fun r => ?_
      have : (0 : ℝ) < 1 + r ^ 2 := by positivity
      field_simp
      ring
    simpa using (h3.pow (m + 1)).div_const (2 * ((m + 1 : ℕ) : ℝ))

/-- The real dimension of `ℂⁿ` (as `EuclideanSpace ℂ (Fin n)`) is `2n`:
`dim_ℝ = dim_ℝ ℂ · dim_ℂ = 2 · n`. -/
theorem finrank_real_euclideanSpace (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_euclideanSpace_fin]

/-- On the zero space `ℂ⁰` Lebesgue measure is the unit point mass: the whole space is the
parallelepiped spanned by the (empty) orthonormal basis, which has volume `1`. -/
theorem volume_univ_fin_zero : (volume : Measure (EuclideanSpace ℂ (Fin 0))) Set.univ = 1 := by
  have h := (stdOrthonormalBasis ℝ (EuclideanSpace ℂ (Fin 0))).volume_parallelepiped
  convert h
  exact (Set.eq_univ_of_forall fun x => (mem_parallelepiped_iff _ x).2
    ⟨0, Set.left_mem_Icc.2 zero_le_one, Subsingleton.elim _ _⟩).symm

/-- **Fubini–Study volume of an affine chart.** With `λ` Lebesgue measure on `ℂⁿ ≅ ℝ²ⁿ` and
`|z|` the Hermitian norm, `∫_{ℂⁿ} (1 + |z|²)^{-(n+1)} dλ(z) = πⁿ / n!`.
For `n ≥ 1` this is polar coordinates (`integral_fun_norm_addHaar`), the unit-ball volume
`πⁿ / n!` in real dimension `2n`, and the radial integral `1/(2n)`; for `n = 0` both sides
are `1`. The exponent `n + 1` (the determinant exponent of the Fubini–Study matrix) makes the
radial integrand decay like `r^{-3}`, so the integral is finite. -/
theorem integral_inv_one_add_norm_sq_pow (n : ℕ) :
    ∫ z : EuclideanSpace ℂ (Fin n), ((1 + ‖z‖ ^ 2) ^ (n + 1))⁻¹ =
      Real.pi ^ n / (n.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : ∀ z : EuclideanSpace ℂ (Fin 0), z = 0 := fun z => Subsingleton.elim z 0
    have h1 : (volume : Measure (EuclideanSpace ℂ (Fin 0))) Set.univ = 1 :=
      volume_univ_fin_zero
    simp_rw [hsub]
    simp [measureReal_def, h1]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := finrank_real_euclideanSpace n
    have hball := InnerProductSpace.volume_ball_of_dim_even hdim
      (0 : EuclideanSpace ℂ (Fin n)) 1
    have h := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℂ (Fin n)))
      (fun r : ℝ => ((1 + r ^ 2) ^ (n + 1))⁻¹)
    simp only [smul_eq_mul, nsmul_eq_mul] at h
    rw [h, hdim, integral_Ioi_pow_mul_inv_one_add_sq_pow hn, measureReal_def, hball]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    norm_num

end RicciFlow.Complex.FubiniStudy
