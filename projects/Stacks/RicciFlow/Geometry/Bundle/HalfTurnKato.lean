/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Bundle.HalfTurn
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The half-turn: what individual lengths give

Source: Differential Geometry Stacks Project, Foundations, The connection Laplacian,
"Comparison with the scalar spectrum" (`connection-laplacian/comparison.html#context`, also
`#plan`), tested on the Möbius example of `projective.html#half-turn` and `#cost`.

We keep the setting of `RicciFlow.Geometry.HalfTurn`: a circle of length `π`, parameterized by
`0 ≤ θ ≤ π`, with the normalized measure `π⁻¹ dθ`; the fiber at `θ` is the line spanned by the
unit vector `u(θ) = (-sin θ, cos θ)`; the two sections are `s₁ = -√2 sin θ u` and
`s₂ = √2 cos θ u`, orthonormal in `L²`; their covariant derivatives differentiate the
coefficient only, `D s₂ = -√2 sin θ u`. The energy of `s₂` is `𝒬(s₂) = π⁻¹ ∫₀^π |D s₂|²`.

The "individual-length route" bounds the energy of one section `s` from below by Kato's
inequality `|d|s|| ≤ |D s|` followed by the scalar Poincaré inequality for the mean-zero part
`f = |s| - π⁻¹ ∫ |s|`: `π⁻¹ ∫ (f′)² ≥ λ₁ π⁻¹ ∫ f²`, where `λ₁ = 4` is the first positive
eigenvalue of `-d²/dθ²` on functions of period `π`. This file computes every quantity in that
chain for `s₂`.

* `lengths`: `|s₁| = √2 |sin θ|` and `|s₂| = √2 |cos θ|`.
* `kato_equality`: where `cos θ ≠ 0` the length `|s₂|` is differentiable with derivative
  `-√2 sin θ · sign (cos θ)`, whose absolute value is `|D s₂| = |coef₂′| = √2 |sin θ|`: Kato's
  inequality is an equality (the bundle has rank one). Hence the length energy
  `π⁻¹ ∫₀^π (|s₂|′)²` equals `𝒬(s₂) = 1` (the single point `θ = π/2`, where `|s₂|` has a
  corner, does not affect the integral).
* `length_route`: the mean of `|s₂|` is `2√2/π` (because `∫₀^π |cos| = 2`), the variance of
  `|s₂|` is `1 - 8/π²`, so the route yields only `𝒬(s₂) ≥ 4 (1 - 8/π²) ≈ 0.758 < 1`. The
  Rayleigh quotient of the mean-zero part is `1 / (1 - 8/π²) ≈ 5.28 > 4`. With `r = 1` and
  `λ₁ = 4`, the constant `λ₁ / (8 (r + 1)²)` recorded from Yuan is `1/8`, while the sharp
  constant `λ₁ / (2 (r + 1))` of the text is `1 = 𝒬(s₂)`.
* `lengths_lose_orthogonality`: `π⁻¹ ∫ |s₁| |s₂| = 2/π > 0`, while `π⁻¹ ∫ ⟨s₁, s₂⟩ = 0` and
  both sections have `L²` norm one: the Gram matrix of the lengths is not the identity.

Kato's inequality in general, the scalar Poincaré inequality with `λ₁ = 4`, the spectrum of the
connection Laplacian (`μ₁ = μ₂ = 1`) and the theorems of Bordoni and Yuan are not proved here;
this file proves the exact values of the quantities in the chain for this example. The loss
therefore comes from the Poincaré step applied to `|s₂|` (not a sine mode) and from discarding
the orthogonality of `s₁, s₂`, not from Kato's step.
-/

open Real

namespace RicciFlow.Geometry.HalfTurn

/-- The frame `u(θ) = (-sin θ, cos θ)` has unit length. -/
theorem dot_frame (θ : ℝ) : dotProduct (frame θ) (frame θ) = 1 := by
  simp [dotProduct, Fin.sum_univ_two, frame]
  linear_combination sin_sq_add_cos_sq θ

/-- The length of the first section is `|s₁| = √2 |sin θ|`, from `|s₁|² = 2 sin² θ`. -/
theorem sqrt_dot_sec₁ (θ : ℝ) : √(dotProduct (sec₁ θ) (sec₁ θ)) = √2 * |sin θ| := by
  rw [dot_sec₁, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs]

/-- The length of the second section is `|s₂| = √2 |cos θ|`, from `|s₂|² = 2 cos² θ`. -/
theorem sqrt_dot_sec₂ (θ : ℝ) : √(dotProduct (sec₂ θ) (sec₂ θ)) = √2 * |cos θ| := by
  rw [dot_sec₂, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs]

/-- **The lengths of the two sections** (part (a)).
For every `θ`, `|s₁(θ)| = √2 |sin θ|` and `|s₂(θ)| = √2 |cos θ|`. Only `|u| = 1` is used. -/
theorem lengths (θ : ℝ) :
    √(dotProduct (sec₁ θ) (sec₁ θ)) = √2 * |sin θ| ∧
      √(dotProduct (sec₂ θ) (sec₂ θ)) = √2 * |cos θ| :=
  ⟨sqrt_dot_sec₁ θ, sqrt_dot_sec₂ θ⟩

/-- The length of `s₂` as a function of `θ` is `√2 |cos θ|`. -/
theorem length₂_eq : (fun t => √(dotProduct (sec₂ t) (sec₂ t))) = fun t => √2 * |cos t| :=
  funext sqrt_dot_sec₂

/-- Pointwise `|D s₂|² = 2 sin² θ`, from `D s₂ = -√2 sin θ u` and `|u| = 1`. -/
theorem dot_covDeriv₂ (θ : ℝ) : dotProduct (covDeriv₂ θ) (covDeriv₂ θ) = 2 * sin θ ^ 2 := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  rw [covDeriv₂_eq, dotProduct_smul, smul_dotProduct, dot_frame, smul_eq_mul, smul_eq_mul]
  linear_combination sin θ ^ 2 * h2

/-- Pointwise `|D s₂| = √2 |sin θ|`. -/
theorem sqrt_dot_covDeriv₂ (θ : ℝ) :
    √(dotProduct (covDeriv₂ θ) (covDeriv₂ θ)) = √2 * |sin θ| := by
  rw [dot_covDeriv₂, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs]

/-- The coefficient derivative has `|coef₂′(θ)| = √2 |sin θ|`. -/
theorem abs_deriv_coef₂ (θ : ℝ) : |deriv coef₂ θ| = √2 * |sin θ| := by
  rw [(hasDerivAt_coef₂ θ).deriv, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < √2)]

/-- Where `cos θ ≠ 0`, the length `|s₂| = √2 |cos|` has derivative
`-√2 sin θ · sign (cos θ)` (chain rule for `|·|` away from `0`). -/
theorem hasDerivAt_length₂ {θ : ℝ} (h : cos θ ≠ 0) :
    HasDerivAt (fun t => √(dotProduct (sec₂ t) (sec₂ t)))
      (-(√2 * sin θ) * (SignType.sign (cos θ) : ℝ)) θ := by
  rw [length₂_eq]
  have hd := ((hasDerivAt_abs h).comp θ (hasDerivAt_cos θ)).const_mul (√2)
  convert hd using 1
  · rfl
  · ring

/-- Where `cos θ ≠ 0`, the derivative of the length has absolute value `√2 |sin θ|`, since
`|sign (cos θ)| = 1`. -/
theorem abs_deriv_length₂ {θ : ℝ} (h : cos θ ≠ 0) :
    |-(√2 * sin θ) * (SignType.sign (cos θ) : ℝ)| = √2 * |sin θ| := by
  have hs : |(SignType.sign (cos θ) : ℝ)| = 1 := by
    rcases h.lt_or_gt with hn | hp
    · simp [sign_neg hn]
    · simp [sign_pos hp]
  rw [abs_mul, hs, mul_one, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < √2)]

/-- Where `cos θ ≠ 0`, `(|s₂|′)² = 2 sin² θ`. -/
theorem deriv_length₂_sq {θ : ℝ} (h : cos θ ≠ 0) :
    deriv (fun t => √(dotProduct (sec₂ t) (sec₂ t))) θ ^ 2 = 2 * sin θ ^ 2 := by
  rw [(hasDerivAt_length₂ h).deriv, ← sq_abs, abs_deriv_length₂ h, mul_pow, sq_abs,
    sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- On `(0, π]` the cosine vanishes only at `π/2`. -/
theorem cos_ne_zero_of_mem {θ : ℝ} (h0 : 0 < θ) (hπ : θ ≤ π) (hne : θ ≠ π / 2) :
    cos θ ≠ 0 := by
  rcases hne.lt_or_gt with hl | hg
  · exact (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hl⟩).ne'
  · exact (cos_neg_of_pi_div_two_lt_of_lt hg (by linarith [pi_pos])).ne

/-- `π⁻¹ ∫₀^π 2 sin² θ dθ = 1`, since `∫₀^π sin² = π/2`. -/
theorem energy_sin : π⁻¹ * ∫ θ in (0 : ℝ)..π, 2 * sin θ ^ 2 = 1 := by
  rw [intervalIntegral.integral_const_mul, integral_sin_sq]
  field_simp
  simp

/-- **Kato's inequality is an equality for `s₂`** (part (b)).
Where `cos θ ≠ 0`, the length `|s₂|` has derivative `-√2 sin θ · sign (cos θ)`, and its
absolute value equals `|D s₂| = |coef₂′(θ)| = √2 |sin θ|`. Integrating, the length energy
`π⁻¹ ∫₀^π (|s₂|′)²` and the section energy `𝒬(s₂) = π⁻¹ ∫₀^π |D s₂|²` are both `1`. The
integrands agree off `θ = π/2`, a null set; there Lean's `deriv` takes the junk value `0`. -/
theorem kato_equality :
    (∀ θ : ℝ, cos θ ≠ 0 →
        HasDerivAt (fun t => √(dotProduct (sec₂ t) (sec₂ t)))
          (-(√2 * sin θ) * (SignType.sign (cos θ) : ℝ)) θ ∧
        |-(√2 * sin θ) * (SignType.sign (cos θ) : ℝ)| =
          √(dotProduct (covDeriv₂ θ) (covDeriv₂ θ)) ∧
        √(dotProduct (covDeriv₂ θ) (covDeriv₂ θ)) = |deriv coef₂ θ|) ∧
      (π⁻¹ * ∫ θ in (0 : ℝ)..π, deriv (fun t => √(dotProduct (sec₂ t) (sec₂ t))) θ ^ 2) = 1 ∧
      (π⁻¹ * ∫ θ in (0 : ℝ)..π, dotProduct (covDeriv₂ θ) (covDeriv₂ θ)) = 1 := by
  have hint : (∫ θ in (0 : ℝ)..π, deriv (fun t => √(dotProduct (sec₂ t) (sec₂ t))) θ ^ 2) =
      ∫ θ in (0 : ℝ)..π, 2 * sin θ ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (π / 2)] with θ hne hmem
    rw [Set.uIoc_of_le pi_pos.le] at hmem
    exact deriv_length₂_sq (cos_ne_zero_of_mem hmem.1 hmem.2 hne)
  refine ⟨fun θ h => ⟨hasDerivAt_length₂ h, ?_, ?_⟩, ?_, ?_⟩
  · rw [abs_deriv_length₂ h, sqrt_dot_covDeriv₂]
  · rw [sqrt_dot_covDeriv₂, abs_deriv_coef₂]
  · rw [hint, energy_sin]
  · simp only [dot_covDeriv₂]
    exact energy_sin

/-- Integral of an absolute value over `[0, π]` for a continuous `F` that is nonnegative on
`[0, π/2]` and nonpositive on `[π/2, π]`: split at `π/2`. -/
theorem integral_abs_split (F : ℝ → ℝ) (hF : Continuous F)
    (h1 : ∀ x ∈ Set.Icc 0 (π / 2), 0 ≤ F x) (h2 : ∀ x ∈ Set.Icc (π / 2) π, F x ≤ 0) :
    ∫ x in (0 : ℝ)..π, |F x| = (∫ x in (0 : ℝ)..π / 2, F x) - ∫ x in π / 2..π, F x := by
  have hc : Continuous fun x => |F x| := continuous_abs.comp hF
  have e1 : ∫ x in (0 : ℝ)..π / 2, |F x| = ∫ x in (0 : ℝ)..π / 2, F x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hx
    exact abs_of_nonneg (h1 x hx)
  have e2 : ∫ x in π / 2..π, |F x| = ∫ x in π / 2..π, -F x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hx
    exact abs_of_nonpos (h2 x hx)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), e1, e2,
    intervalIntegral.integral_neg]
  ring

/-- `∫₀^π |cos θ| dθ = 2`: `∫₀^{π/2} cos = 1` and `∫_{π/2}^π cos = -1`. -/
theorem integral_abs_cos : ∫ x in (0 : ℝ)..π, |cos x| = 2 := by
  rw [integral_abs_split cos continuous_cos
    (fun x hx => cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hx.1], hx.2⟩)
    (fun x hx => cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [pi_pos, hx.2]))]
  simp [integral_cos]
  norm_num

/-- `∫₀^π |sin θ cos θ| dθ = 1`: `∫₀^{π/2} sin cos = 1/2` and `∫_{π/2}^π sin cos = -1/2`. -/
theorem integral_abs_sin_mul_cos : ∫ x in (0 : ℝ)..π, |sin x * cos x| = 1 := by
  rw [integral_abs_split (fun x => sin x * cos x) (by fun_prop)
    (fun x hx => mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [pi_pos, hx.2]))
      (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hx.1], hx.2⟩))
    (fun x hx => mul_nonpos_of_nonneg_of_nonpos
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [pi_pos, hx.1]) hx.2)
      (cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [pi_pos, hx.2])))]
  simp [integral_sin_mul_cos₁]
  norm_num

/-- `∫₀^π |s₂| dθ = 2√2`. -/
theorem integral_length₂ : ∫ θ in (0 : ℝ)..π, √(dotProduct (sec₂ θ) (sec₂ θ)) = 2 * √2 := by
  simp only [sqrt_dot_sec₂, intervalIntegral.integral_const_mul, integral_abs_cos]
  ring

/-- The variance of the length: `π⁻¹ ∫₀^π (|s₂| - 2√2/π)² dθ = 1 - 8/π²`. Expanding the
square, it is `π⁻¹ ∫ |s₂|² - (2√2/π)² = 1 - 8/π²`. -/
theorem variance_length₂ :
    π⁻¹ * ∫ θ in (0 : ℝ)..π, (√(dotProduct (sec₂ θ) (sec₂ θ)) - 2 * √2 / π) ^ 2 =
      1 - 8 / π ^ 2 := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hpt : ∀ θ, (√(dotProduct (sec₂ θ) (sec₂ θ)) - 2 * √2 / π) ^ 2 =
      2 * cos θ ^ 2 - 8 / π * |cos θ| + 8 / π ^ 2 := by
    intro θ
    rw [sqrt_dot_sec₂]
    have hc : |cos θ| ^ 2 = cos θ ^ 2 := sq_abs _
    linear_combination (|cos θ| ^ 2 - 4 * |cos θ| / π + 4 / π ^ 2) * h2 + 2 * hc
  simp only [hpt]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos_sq,
    integral_abs_cos, intervalIntegral.integral_const]
  · simp
    field_simp
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- **What the individual-length route gives for `s₂`** (parts (c), (d), (f)).
The mean of `|s₂|` for `π⁻¹ dθ` is `2√2/π` and its variance is `1 - 8/π²`. The constant
`4 (1 - 8/π²)` is positive and below `1` (from `3 < π < 3.15`): Kato's step followed by the
scalar Poincaré inequality with `λ₁ = 4` would give only `𝒬(s₂) ≥ 4 (1 - 8/π²) ≈ 0.758`,
whereas `𝒬(s₂) = 1`. Equivalently the Rayleigh quotient of the mean-zero part of `|s₂|` is
`1 / (1 - 8/π²) ≈ 5.28 > 4`. Finally, for `r = 1` and `λ₁ = 4`, the constant
`λ₁ / (8 (r + 1)²)` recorded from Yuan is `1/8`, and the sharp `λ₁ / (2 (r + 1))` equals
`𝒬(s₂) = 1`. The Poincaré inequality and the eigenvalue statements are not proved here. -/
theorem length_route :
    (π⁻¹ * ∫ θ in (0 : ℝ)..π, √(dotProduct (sec₂ θ) (sec₂ θ))) = 2 * √2 / π ∧
      (π⁻¹ * ∫ θ in (0 : ℝ)..π, (√(dotProduct (sec₂ θ) (sec₂ θ)) - 2 * √2 / π) ^ 2) =
        1 - 8 / π ^ 2 ∧
      0 < 4 * (1 - 8 / π ^ 2) ∧ 4 * (1 - 8 / π ^ 2) < 1 ∧
      (π⁻¹ * ∫ θ in (0 : ℝ)..π, deriv (fun t => √(dotProduct (sec₂ t) (sec₂ t))) θ ^ 2) /
          (π⁻¹ * ∫ θ in (0 : ℝ)..π, (√(dotProduct (sec₂ θ) (sec₂ θ)) - 2 * √2 / π) ^ 2) =
        1 / (1 - 8 / π ^ 2) ∧
      4 < 1 / (1 - 8 / π ^ 2) ∧
      (4 : ℝ) / (8 * (1 + 1) ^ 2) = 1 / 8 ∧
      (4 : ℝ) / (2 * (1 + 1)) =
        π⁻¹ * ∫ θ in (0 : ℝ)..π, dotProduct (covDeriv₂ θ) (covDeriv₂ θ) := by
  have hπ9 : 9 < π ^ 2 := by nlinarith [pi_gt_three]
  have hπ10 : π ^ 2 < 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hpos : 0 < 1 - 8 / π ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  have hlt : 4 * (1 - 8 / π ^ 2) < 1 := by
    have h8 : 3 / 4 < 8 / π ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  refine ⟨?_, variance_length₂, by linarith, hlt, ?_, ?_, by norm_num, ?_⟩
  · rw [integral_length₂, div_eq_inv_mul]
  · rw [kato_equality.2.1, variance_length₂]
  · rw [lt_div_iff₀ hpos]
    linarith
  · rw [kato_equality.2.2]
    norm_num

/-- **Lengths lose orthogonality** (part (e)).
For `π⁻¹ dθ`, the sections `s₁, s₂` are orthonormal (`RicciFlow.Geometry.HalfTurn`), but their
lengths are not orthogonal: `π⁻¹ ∫₀^π |s₁| |s₂| = 2 π⁻¹ ∫₀^π |sin θ cos θ| = 2/π > 0`. -/
theorem lengths_lose_orthogonality :
    (π⁻¹ * ∫ θ in (0 : ℝ)..π,
        √(dotProduct (sec₁ θ) (sec₁ θ)) * √(dotProduct (sec₂ θ) (sec₂ θ))) = 2 / π ∧
      0 < 2 / π ∧
      (π⁻¹ * ∫ θ in (0 : ℝ)..π, dotProduct (sec₁ θ) (sec₁ θ)) = 1 ∧
      (π⁻¹ * ∫ θ in (0 : ℝ)..π, dotProduct (sec₂ θ) (sec₂ θ)) = 1 ∧
      (π⁻¹ * ∫ θ in (0 : ℝ)..π, dotProduct (sec₁ θ) (sec₂ θ)) = 0 := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hpt : ∀ θ, √(dotProduct (sec₁ θ) (sec₁ θ)) * √(dotProduct (sec₂ θ) (sec₂ θ)) =
      2 * |sin θ * cos θ| := by
    intro θ
    rw [sqrt_dot_sec₁, sqrt_dot_sec₂, abs_mul]
    linear_combination |sin θ| * |cos θ| * h2
  obtain ⟨o1, o2, o12, -⟩ := sections_orthonormal
  refine ⟨?_, by positivity, o1, o2, o12⟩
  simp only [hpt, intervalIntegral.integral_const_mul, integral_abs_sin_mul_cos]
  rw [div_eq_inv_mul]
  ring

end RicciFlow.Geometry.HalfTurn
