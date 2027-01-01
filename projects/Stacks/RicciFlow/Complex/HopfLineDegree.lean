/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Complex.FubiniStudyVolume

/-! # The tautological line over `ℂℙ¹` has degree `−1`

Source: DG Stacks, `complex-geometry/holomorphic-vector-bundles/hopf.html`
(`#local`, `#phase`, `#curvature`, `#winding`).

The tautological line `T = 𝒪(−1)` over `ℂℙ¹` has fibre `ℂ · (z₀, z₁) ⊂ ℂ²` over `[z₀ : z₁]`.
It carries the metric induced from the standard Hermitian inner product of `ℂ²`. Write
`f(z) = 1 + |z|²` throughout.

* **Unit sections.** On the chart `U₀ = {[1 : z]}` the vector `(1, z)` spans the fibre and has
  length `√f(z)`, so `p(z) = (1, z)/√f(z)` (`northFrame`) is a unit section. On
  `U₁ = {[w : 1]}` the unit section is `q(w) = (w, 1)/√f(w)` (`southFrame`).
* **Transition phase.** Over `z ≠ 0` the point `[1 : z] = [1/z : 1]`, and
  `p(z) = (z/|z|) · q(1/z)` (`northFrame_eq_smul_southFrame`). The phase `τ(z) = z/|z|` restricted
  to the circle `z = e^{iθ}` is `e^{iθ}` (`phase_exp`): it turns once, positively.
* **Connection and curvature.** In the holomorphic frame `(1, z)` the metric is `h = f`, and the
  Chern connection form is `A = ∂ log h = (z̄/f) dz`. In real coordinates `z = x + iy` its
  coefficient is `G(x, y) = (x − iy)/(1 + x² + y²)` (`connCoeff`). It is the Wirtinger derivative
  `∂_z log f = (∂ₓ − i∂ᵧ) log f / 2` (`connCoeff_eq_dz_log`). The curvature is
  `F = dA = ∂_{z̄} G dz̄ ∧ dz = −∂_{z̄} G dz ∧ dz̄`, and
  `∂_{z̄} G = (∂ₓ G + i ∂ᵧ G)/2 = 1/f²` (`curvatureCoeff_eq`): the two partial derivatives
  (`hasDerivAt_connCoeff_fst`, `hasDerivAt_connCoeff_snd`) combine to `2/f − 2|z|²/f²`, and
  `f − |z|² = 1`. Hence `F = −dz ∧ dz̄/f² = i ω` with `ω = i dz ∧ dz̄/f² = (2/f²) dx ∧ dy`,
  because `dz ∧ dz̄ = −2i dx ∧ dy`.
* **Degree.** `∫_ℂ f^{-2} dx dy = π` (`integral_inv_one_add_norm_sq_sq`, the case `n = 1` of
  `RicciFlow.Complex.FubiniStudy.integral_inv_one_add_norm_sq_pow`, reproved on `ℂ`). The chart
  `U₀` has full measure in `ℂℙ¹`, so `deg T = (1/2π) ∫ i F = −(1/2π) ∫ (2/f²) dx dy = −1`
  (`degree_tautological`). The dual line `T* = 𝒪(1)` has curvature `−F` and degree `+1`
  (`degree_dual`).

This file proves the displayed identities for the explicit coefficients. It does not define
line bundles, connections or Chern classes as global objects.
-/

namespace RicciFlow.Complex.HopfLine

open MeasureTheory

/-- The unit section `p(z) = (1, z)/√(1 + |z|²)` of the tautological line over the chart
`U₀ = {[1 : z]}` of `ℂℙ¹`, as a vector of `ℂ²` with its standard Hermitian norm. -/
noncomputable def northFrame (z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  ((Real.sqrt (1 + ‖z‖ ^ 2) : ℂ))⁻¹ • !₂[1, z]

/-- The unit section `q(w) = (w, 1)/√(1 + |w|²)` of the tautological line over the chart
`U₁ = {[w : 1]}` of `ℂℙ¹`. -/
noncomputable def southFrame (w : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  ((Real.sqrt (1 + ‖w‖ ^ 2) : ℂ))⁻¹ • !₂[w, 1]

/-- The coefficient `G` of the Chern connection form `A = G dz = (z̄ / (1 + |z|²)) dz` of the
tautological line in the holomorphic frame `(1, z)`, written in real coordinates `z = x + iy`:
`G(x, y) = (x − iy)/(1 + x² + y²)`. -/
noncomputable def connCoeff (x y : ℝ) : ℂ :=
  ((x : ℂ) - y * Complex.I) / ((1 + x ^ 2 + y ^ 2 : ℝ) : ℂ)

/-- Rescaling a vector of length `√s`, `s > 0`, by the real factor `1/√s` gives a unit vector. -/
private theorem norm_inv_sqrt_smul {s : ℝ} (hs : 0 < s) {v : EuclideanSpace ℂ (Fin 2)}
    (hv : ‖v‖ = Real.sqrt s) : ‖((Real.sqrt s : ℂ))⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hv]
  exact inv_mul_cancel₀ (Real.sqrt_pos.2 hs).ne'

/-- The Hermitian length of `(a, b) ∈ ℂ²` is `√(|a|² + |b|²)`. -/
private theorem norm_vec_two (a b : ℂ) :
    ‖(!₂[a, b] : EuclideanSpace ℂ (Fin 2))‖ = Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

/-- **`p` is a unit section.** `|(1, z)|² = 1 + |z|²`, so `(1, z)/√(1 + |z|²)` has length `1`. -/
theorem norm_northFrame (z : ℂ) : ‖northFrame z‖ = 1 :=
  norm_inv_sqrt_smul (by positivity) (by rw [norm_vec_two, norm_one, one_pow])

/-- **`q` is a unit section.** `|(w, 1)|² = |w|² + 1`, so `(w, 1)/√(1 + |w|²)` has length `1`. -/
theorem norm_southFrame (w : ℂ) : ‖southFrame w‖ = 1 :=
  norm_inv_sqrt_smul (by positivity) (by rw [norm_vec_two, norm_one, one_pow, add_comm])

/-- For `r = |z| > 0`: `√(1 + |1/z|²) = √(1 + |z|²)/|z|`, because
`1 + r⁻² = (1 + r²)/r²`. -/
private theorem sqrt_one_add_norm_inv_sq {z : ℂ} (hz : z ≠ 0) :
    Real.sqrt (1 + ‖z⁻¹‖ ^ 2) = Real.sqrt (1 + ‖z‖ ^ 2) / ‖z‖ := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hs : 0 < Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs2 : Real.sqrt (1 + ‖z‖ ^ 2) ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [← Real.sqrt_sq (div_pos hs hr).le, norm_inv, div_pow, hs2]
  congr 1
  field_simp
  ring

/-- **Transition between the unit sections.** Over `z ≠ 0`, where `[1 : z] = [1/z : 1]`,
`p(z) = (z/|z|) · q(1/z)`. Indeed `(1, z) = z · (1/z, 1)` and
`√(1 + |1/z|²) = √(1 + |z|²)/|z|`, so the factor is `z · |z|⁻¹`, a unit complex number. The
hypothesis `z ≠ 0` is where both charts are defined. -/
theorem northFrame_eq_smul_southFrame {z : ℂ} (hz : z ≠ 0) :
    northFrame z = (z / (‖z‖ : ℂ)) • southFrame z⁻¹ := by
  have hr : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  have hs : ((Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  unfold northFrame southFrame
  rw [sqrt_one_add_norm_inv_sq hz, smul_smul]
  ext i
  fin_cases i <;> simp <;> field_simp

/-- **One positive turn.** On the unit circle `z = e^{iθ}` the transition phase
`τ(z) = z/|z|` equals `e^{iθ}` itself, since `|e^{iθ}| = 1`. As `θ` runs over `[0, 2π]` the phase
winds once around the circle in the positive direction. -/
theorem phase_exp (θ : ℝ) :
    Complex.exp (θ * Complex.I) / (‖Complex.exp (θ * Complex.I)‖ : ℂ) =
      Complex.exp (θ * Complex.I) := by
  rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one]

/-- The denominator `1 + x² + y²` is nonzero as a complex number. -/
private theorem one_add_sq_add_sq_ne_zero (x y : ℝ) :
    (1 + (x : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by
  exact_mod_cast (by positivity : (0 : ℝ) < 1 + x ^ 2 + y ^ 2).ne'

/-- `G(x, y)` as the restriction of the complex rational function `(w − iy)/(1 + w² + y²)` to
real `w = x`, or of `(x − iw)/(1 + x² + w²)` to real `w = y`. -/
private theorem connCoeff_eq (x y : ℝ) :
    connCoeff x y = ((x : ℂ) - y * Complex.I) / (1 + (x : ℂ) ^ 2 + (y : ℂ) ^ 2) := by
  simp only [connCoeff]
  push_cast
  rfl

/-- **`∂ₓ G`.** `∂ₓ G = 1/f − 2x (x − iy)/f²` with `f = 1 + x² + y²` (quotient rule; the
numerator `x − iy` has `x`-derivative `1`, the denominator has `x`-derivative `2x`). -/
theorem hasDerivAt_connCoeff_fst (x y : ℝ) :
    HasDerivAt (fun t : ℝ => connCoeff t y)
      (1 / ((1 + x ^ 2 + y ^ 2 : ℝ) : ℂ) -
        2 * x * ((x : ℂ) - y * Complex.I) / ((1 + x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ 2) x := by
  have hD := one_add_sq_add_sq_ne_zero x y
  have h := ((hasDerivAt_id' (x : ℂ)).sub_const ((y : ℂ) * Complex.I)).div
    (((hasDerivAt_pow 2 (x : ℂ)).const_add 1).add_const ((y : ℂ) ^ 2)) hD
  simp_rw [connCoeff_eq]
  refine h.comp_ofReal.congr_deriv ?_
  push_cast
  field_simp

/-- **`∂ᵧ G`.** `∂ᵧ G = −i/f − 2y (x − iy)/f²` with `f = 1 + x² + y²` (quotient rule; the
numerator `x − iy` has `y`-derivative `−i`, the denominator has `y`-derivative `2y`). -/
theorem hasDerivAt_connCoeff_snd (x y : ℝ) :
    HasDerivAt (fun t : ℝ => connCoeff x t)
      (-Complex.I / ((1 + x ^ 2 + y ^ 2 : ℝ) : ℂ) -
        2 * y * ((x : ℂ) - y * Complex.I) / ((1 + x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ 2) y := by
  have hD := one_add_sq_add_sq_ne_zero x y
  have h := (((hasDerivAt_id' (y : ℂ)).mul_const Complex.I).const_sub (x : ℂ)).div
    ((hasDerivAt_pow 2 (y : ℂ)).const_add (1 + (x : ℂ) ^ 2)) hD
  simp_rw [connCoeff_eq]
  refine h.comp_ofReal.congr_deriv ?_
  push_cast
  field_simp

/-- **The connection is `∂ log h`.** With `h = 1 + |z|² = 1 + x² + y²` the squared length of
the holomorphic frame `(1, z)`, the Wirtinger derivative
`∂_z log h = (∂ₓ log h − i ∂ᵧ log h)/2 = (2x − 2iy)/(2h)` is the connection coefficient
`G = z̄/h`. -/
theorem connCoeff_eq_dz_log (x y : ℝ) :
    (((deriv (fun t : ℝ => Real.log (1 + t ^ 2 + y ^ 2)) x : ℝ) : ℂ) -
        Complex.I * ((deriv (fun t : ℝ => Real.log (1 + x ^ 2 + t ^ 2)) y : ℝ) : ℂ)) / 2 =
      connCoeff x y := by
  have hf : (1 + x ^ 2 + y ^ 2 : ℝ) ≠ 0 := by positivity
  rw [((((hasDerivAt_pow 2 x).const_add 1).add_const (y ^ 2)).log hf).deriv,
    (((hasDerivAt_pow 2 y).const_add (1 + x ^ 2)).log hf).deriv, connCoeff]
  have := one_add_sq_add_sq_ne_zero x y
  push_cast
  field_simp

/-- **Curvature coefficient.** `∂_{z̄} G = (∂ₓ G + i ∂ᵧ G)/2 = 1/(1 + x² + y²)²`.
Adding the two partial derivatives gives `2/f − 2(x − iy)(x + iy)/f² = 2(f − x² − y²)/f²`,
and `f − x² − y² = 1`. So the curvature of the tautological line is
`F = −∂_{z̄} G dz ∧ dz̄ = −dz ∧ dz̄/f²`; at the origin the coefficient is `1`. -/
theorem curvatureCoeff_eq (x y : ℝ) :
    (deriv (fun t : ℝ => connCoeff t y) x +
        Complex.I * deriv (fun t : ℝ => connCoeff x t) y) / 2 =
      (((1 + x ^ 2 + y ^ 2) ^ 2 : ℝ) : ℂ)⁻¹ := by
  rw [(hasDerivAt_connCoeff_fst x y).deriv, (hasDerivAt_connCoeff_snd x y).deriv]
  have := one_add_sq_add_sq_ne_zero x y
  push_cast
  field_simp
  linear_combination (2 * (y : ℂ) ^ 2 - (1 + (x : ℂ) ^ 2 + (y : ℂ) ^ 2)) * Complex.I_sq

/-- **Area of `ℂℙ¹`.** `∫_ℂ (1 + |z|²)^{-2} dλ = π`, with `λ` Lebesgue measure on `ℂ ≅ ℝ²`.
Polar coordinates (`integral_fun_norm_addHaar`) give `2 · λ(B) · ∫₀^∞ r (1 + r²)^{-2} dr`, with
`λ(B) = π` and the radial integral `1/2`
(`RicciFlow.Complex.FubiniStudy.integral_Ioi_pow_mul_inv_one_add_sq_pow` at `n = 1`). -/
theorem integral_inv_one_add_norm_sq_sq :
    ∫ z : ℂ, ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ = Real.pi := by
  have h := integral_fun_norm_addHaar (volume : Measure ℂ) (fun r : ℝ => ((1 + r ^ 2) ^ 2)⁻¹)
  have hr := FubiniStudy.integral_Ioi_pow_mul_inv_one_add_sq_pow (n := 1) one_pos
  simp only [smul_eq_mul, nsmul_eq_mul, Complex.finrank_real_complex] at h
  simp only [Nat.reduceAdd, Nat.cast_one, mul_one] at hr
  rw [h, hr, measureReal_def, Complex.volume_ball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.coe_toReal, NNReal.coe_real_pi]
  push_cast
  ring

/-- **The tautological line has degree `−1`.** `i F_T = i · (i ω) = −ω = −(2/f²) dx ∧ dy`, so
`deg T = (1/2π) ∫_ℂ i F_T = −(1/2π) · 2 · π = −1`; the chart `U₀ = ℂ` misses only one point of
`ℂℙ¹`, which has measure zero. -/
theorem degree_tautological :
    1 / (2 * Real.pi) * ∫ z : ℂ, -(2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹) = -1 := by
  rw [integral_neg, integral_const_mul, integral_inv_one_add_norm_sq_sq]
  field_simp [Real.pi_ne_zero]

/-- **The dual line `𝒪(1)` has degree `+1`.** The dual metric `1/f` has curvature
`F_{T*} = −F_T = −i ω`, so `deg T* = (1/2π) ∫ (2/f²) dx dy = 1`. -/
theorem degree_dual :
    1 / (2 * Real.pi) * ∫ z : ℂ, 2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ = 1 := by
  rw [integral_const_mul, integral_inv_one_add_norm_sq_sq]
  field_simp [Real.pi_ne_zero]

end RicciFlow.Complex.HopfLine
