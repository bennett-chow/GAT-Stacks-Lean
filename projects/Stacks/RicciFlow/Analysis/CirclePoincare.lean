/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.RealDeriv

/-! # The Poincaré inequality on a circle, by Fourier series

Source page: `harmonic-functions/eigenvalues.html#poincare` of the Differential Geometry Stacks
Project (the circle case of the Poincaré inequality), and the circle case of the coefficient
inequality `RicciFlow.Analysis.SpectralGap.poincare_best_constant`.

Let `L > 0` and view a function `f` on `[a, b]`, `b - a = L`, with `f(a) = f(b)`, as a function
on the circle `ℝ / Lℤ` of length `L`. The Laplacian `-d²/dx²` on this circle has eigenfunctions
`e^{2πinx/L}` (`n ∈ ℤ`) with eigenvalues `(2πn/L)²`; the first nonzero one is `λ₁ = (2π/L)²`.
The main result, `poincare_interval`, is the Poincaré (Wirtinger) inequality
`λ₁ ∫ₐᵇ |f|² ≤ ∫ₐᵇ |f'|²` for `f` with mean zero, `∫ₐᵇ f = 0`, `f(a) = f(b)` and a continuous
derivative `f'` on `[a, b]`.

The proof uses the Fourier coefficients `cₙ(f) = L⁻¹ ∫ₐᵇ e^{-2πinx/L} f(x) dx` (Mathlib's
`fourierCoeffOn`). Integration by parts with `f(a) = f(b)` gives `cₙ(f') = (2πin/L) cₙ(f)` for
`n ≠ 0` (`fourierCoeffOn_deriv`), mean zero gives `c₀(f) = 0` (`fourierCoeffOn_zero_eq`), and
Parseval's identity `∑ₙ |cₙ(g)|² = L⁻¹ ∫ₐᵇ |g|²` (Mathlib's `hasSum_sq_fourierCoeffOn`) turns the
termwise bound `(2π/L)² |cₙ(f)|² ≤ |cₙ(f')|²` into the inequality for the integrals.

* `poincare_interval`: complex-valued, any interval `[a, b]`, constant `(2π/(b - a))²`.
* `poincare_two_pi`: the circle of length `2π`, where the constant is `λ₁ = 1`; `sin` attains it.
* `poincare_real`: the real-valued form.

Both side conditions are needed. The constant `1` is periodic with `∫ |f'|² = 0 < ∫ |f|²`; on
`[0, 2π]`, `f(x) = x - π` has mean zero but `f(0) ≠ f(2π)`, and `∫ f² = 2π³/3 > 2π = ∫ f'²`.
-/

open MeasureTheory Complex

namespace RicciFlow.Analysis.CirclePoincare

/-- A function continuous on the closed interval `[a, b]` is square integrable on `(a, b]`.
This is the hypothesis of Mathlib's Parseval identity `hasSum_sq_fourierCoeffOn`. The proof bounds
`‖g‖` by a constant on the compact set `[a, b]`; the measure of `(a, b]` is finite. -/
theorem memLp_two_of_continuousOn {a b : ℝ} {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Icc a b)) :
    MemLp g 2 (volume.restrict (Set.Ioc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  refine MemLp.of_bound ((hg.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioc) C ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2
    (Filter.Eventually.of_forall fun x hx ↦ hC x (Set.Ioc_subset_Icc_self hx))

/-- The zeroth Fourier coefficient on `[a, b]` is the mean value: since the zeroth mode is the
constant `1`, `c₀(f) = (b - a)⁻¹ ∫ₐᵇ f`. So `c₀(f) = 0` exactly when `f` has mean zero. -/
theorem fourierCoeffOn_zero_eq {a b : ℝ} (hab : a < b) (f : ℝ → ℂ) :
    fourierCoeffOn hab f 0 = (1 / (b - a)) • ∫ x in a..b, f x := by
  simp [fourierCoeffOn_eq_integral]

/-- **Fourier coefficients of a derivative.** Let `L = b - a` and let
`cₙ(g) = L⁻¹ ∫ₐᵇ e^{-2πinx/L} g(x) dx` be the `n`-th Fourier coefficient on `[a, b]`. If `f` has
derivative `f'` at every point of `[a, b]`, `f'` is integrable, and `f(a) = f(b)`, then for
`n ≠ 0`
`cₙ(f') = (2πin/L) cₙ(f)`.
This is integration by parts (Mathlib's `fourierCoeffOn_of_hasDerivAt`): the boundary term is a
multiple of `f(b) - f(a)`, which vanishes by periodicity `hper`. -/
theorem fourierCoeffOn_deriv {a b : ℝ} (hab : a < b) {f f' : ℝ → ℂ} {n : ℤ} (hn : n ≠ 0)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hf' : IntervalIntegrable f' volume a b)
    (hper : f a = f b) :
    fourierCoeffOn hab f' n = 2 * Real.pi * I * n / (b - a) * fourierCoeffOn hab f n := by
  have h := fourierCoeffOn_of_hasDerivAt hab hn (by rwa [Set.uIcc_of_le hab.le]) hf'
  rw [hper, sub_self, mul_zero, zero_sub] at h
  have hL : ((b : ℂ) - a) ≠ 0 := by
    rw [← ofReal_sub]; exact ofReal_ne_zero.2 (sub_pos.2 hab).ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
  rw [h]
  field_simp

/-- **Poincaré (Wirtinger) inequality on a circle of length `L = b - a`.** Let `f : ℝ → ℂ` have
derivative `f'` at every point of `[a, b]`, with `f'` continuous on `[a, b]`. Assume that
`f(a) = f(b)` (so `f` closes up to a continuous function on the circle `ℝ / Lℤ`) and that `f`
has mean zero, `∫ₐᵇ f = 0`. Then
`(2π / L)² ∫ₐᵇ |f|² ≤ ∫ₐᵇ |f'|²`.
The constant `(2π / L)²` is the first nonzero eigenvalue of `-d²/dx²` on that circle.

Proof. Parseval (`hasSum_sq_fourierCoeffOn`) gives `∑ₙ |cₙ(f)|² = L⁻¹ ∫ |f|²` and the same for
`f'`; continuity gives the square integrability. Mean zero gives `c₀(f) = 0`. For `n ≠ 0`,
periodicity gives `cₙ(f') = (2πin/L) cₙ(f)`, so `|cₙ(f')|² = (2πn/L)² |cₙ(f)|²`, which is at
least `(2π/L)² |cₙ(f)|²` because `|n| ≥ 1`. Compare the two series term by term and multiply by
`L > 0`. Each hypothesis is needed: `f ≡ 1` is periodic but not of mean zero, and on `[0, 2π]`
the function `x - π` has mean zero but is not periodic, with `∫ |f|² = 2π³/3 > 2π = ∫ |f'|²`. -/
theorem poincare_interval {a b : ℝ} (hab : a < b) {f f' : ℝ → ℂ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Set.Icc a b))
    (hper : f a = f b) (hmean : ∫ x in a..b, f x = 0) :
    (2 * Real.pi / (b - a)) ^ 2 * ∫ x in a..b, ‖f x‖ ^ 2 ≤ ∫ x in a..b, ‖f' x‖ ^ 2 := by
  have hL : 0 < b - a := sub_pos.2 hab
  have hfc : ContinuousOn f (Set.Icc a b) :=
    fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hf'i : IntervalIntegrable f' volume a b :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hab.le])
  have Hf := hasSum_sq_fourierCoeffOn hab (memLp_two_of_continuousOn hfc)
  have Hf' := hasSum_sq_fourierCoeffOn hab (memLp_two_of_continuousOn hf')
  have key : ∀ n : ℤ, (2 * Real.pi / (b - a)) ^ 2 * ‖fourierCoeffOn hab f n‖ ^ 2 ≤
      ‖fourierCoeffOn hab f' n‖ ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : fourierCoeffOn hab f 0 = 0 := by simp [fourierCoeffOn_zero_eq, hmean]
      rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero]
      positivity
    · rw [fourierCoeffOn_deriv hab hn hf hf'i hper, norm_mul, mul_pow]
      gcongr
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have e : ‖2 * (Real.pi : ℂ) * I * n / (b - a)‖ = 2 * Real.pi * |(n : ℝ)| / (b - a) := by
        rw [← ofReal_sub, norm_div, norm_mul, norm_mul, norm_mul, norm_I, Complex.norm_real,
          Complex.norm_real, Complex.norm_intCast, Real.norm_of_nonneg Real.pi_pos.le,
          Real.norm_of_nonneg hL.le]
        norm_num
      rw [e]
      gcongr ?_ / _
      nlinarith [Real.pi_pos]
  have := hasSum_le key (Hf.mul_left _) Hf'
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm _ (b - a)⁻¹, mul_assoc] at this
  exact le_of_mul_le_mul_left this (inv_pos.2 hL)

/-- **Poincaré inequality on the circle of length `2π`.** If `f : ℝ → ℂ` is differentiable on
`[0, 2π]` with continuous derivative `f'`, `f(0) = f(2π)` and `∫₀^{2π} f = 0`, then
`∫₀^{2π} |f|² ≤ ∫₀^{2π} |f'|²`. The constant `1` is the first nonzero eigenvalue `λ₁ = 1` of the
circle of length `2π`, and `f = sin` gives equality. This is `poincare_interval` with `L = 2π`. -/
theorem poincare_two_pi {f f' : ℝ → ℂ}
    (hf : ∀ x ∈ Set.Icc 0 (2 * Real.pi), HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Set.Icc 0 (2 * Real.pi)))
    (hper : f 0 = f (2 * Real.pi)) (hmean : ∫ x in 0..2 * Real.pi, f x = 0) :
    ∫ x in 0..2 * Real.pi, ‖f x‖ ^ 2 ≤ ∫ x in 0..2 * Real.pi, ‖f' x‖ ^ 2 := by
  have h := poincare_interval (by positivity) hf hf' hper hmean
  rwa [sub_zero, div_self (by positivity), one_pow, one_mul] at h

/-- **Real-valued form of `poincare_interval`.** If `f : ℝ → ℝ` has derivative `f'` on `[a, b]`,
with `f'` continuous there, `f(a) = f(b)` and `∫ₐᵇ f = 0`, then
`(2π / (b - a))² ∫ₐᵇ f² ≤ ∫ₐᵇ f'²`. Proof: apply `poincare_interval` to the complex-valued
function `x ↦ (f x : ℂ)`, whose modulus squared is `f²`. -/
theorem poincare_real {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Set.Icc a b))
    (hper : f a = f b) (hmean : ∫ x in a..b, f x = 0) :
    (2 * Real.pi / (b - a)) ^ 2 * ∫ x in a..b, f x ^ 2 ≤ ∫ x in a..b, f' x ^ 2 := by
  have h := poincare_interval hab (f := fun x ↦ (f x : ℂ)) (f' := fun x ↦ (f' x : ℂ))
    (fun x hx ↦ (hf x hx).ofReal_comp) (continuous_ofReal.comp_continuousOn hf')
    (by rw [hper]) (by rw [intervalIntegral.integral_ofReal, hmean, ofReal_zero])
  simpa [Complex.norm_real, sq_abs] using h

end RicciFlow.Analysis.CirclePoincare
