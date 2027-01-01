/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The sine test in the Bonnet–Myers index sum

This file checks the one-variable calculation in the second-variation proof of the
Bonnet–Myers theorem, on the page `riemannian-geometry/foundations/bonnet-myers/`
of the Differential Geometry Stacks Project (sections "The index sum" and "Calculation").

Let `γ : [0, L] → M` be a unit speed minimizing geodesic in a Riemannian `n`-manifold, `n ≥ 2`,
with `T = γ'`, and suppose `Ric(T, T) ≥ (n − 1) k` for `0 < t < L`, where `k > 0`.
Testing the index form on `V_i = f E_i` with a parallel orthonormal frame `E_i ⟂ T` and
`f(t) = sin(π t / L)`, and summing over `i`, gives
`0 ≤ ∑ I(V_i, V_i) = ∫₀ᴸ ((n − 1)(f')² − f² Ric(T, T)) dt`.
The scalar facts proved here are

* `∫₀ᴸ f² dt = L / 2` (`integral_sin_sq`);
* `∫₀ᴸ (f')² dt = (π / L)² ∫₀ᴸ f² dt` (`integral_deriv_sq`);
* `∫₀ᴸ ((n − 1)(f')² − f² Ric(T, T)) dt ≤ ((n − 1) L / 2)(π² / L² − k)` (`index_sum_le`);
* if that integral is nonnegative then `L ≤ π / √k` (`length_le_of_index_sum_nonneg`).

The geometric input (the index form inequality for a minimizing segment and the sum over a
parallel frame) is not formalized here: `Ric(T, T)` along the segment enters only as a real
function `ric` of `t`. Ziyang Qin's `DifferentialGeometry` library proves the manifold version
(`DifferentialGeometry/Geometry/Comparison/BonnetMyers/LengthBound.lean`); this file is a
self-contained check of the calculation on the page.
-/

namespace RicciFlow.Geometry.Comparison.BonnetMyersSine

/-- The test function `f(t) = sin(π t / L)` has derivative `f'(t) = (π / L) cos(π t / L)`.
No hypothesis on `L` is needed here (for `L = 0` Lean reads `π t / 0` as `0`). -/
theorem hasDerivAt_sine {L : ℝ} (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s / L))
      (Real.cos (Real.pi * t / L) * (Real.pi / L)) t := by
  have h := (((hasDerivAt_id t).const_mul Real.pi).div_const L).sin
  simpa [mul_one] using h

/-- The derivative of `f(t) = sin(π t / L)` as a function value:
`f'(t) = cos(π t / L) · (π / L)`. -/
theorem deriv_sine {L : ℝ} (t : ℝ) :
    deriv (fun s : ℝ => Real.sin (Real.pi * s / L)) t =
      Real.cos (Real.pi * t / L) * (Real.pi / L) :=
  (hasDerivAt_sine t).deriv

/-- **The weight integral.** For `L > 0`, `∫₀ᴸ sin²(π t / L) dt = L / 2`.
Substitute `x = π t / L`, which maps `[0, L]` onto `[0, π]` with `dt = (L / π) dx`
(this uses `L ≠ 0`), and use `∫₀^π sin² x dx = π / 2`; equivalently `2 sin² = 1 − cos(2·)`
and the cosine integrates to zero over a full period. -/
theorem integral_sin_sq {L : ℝ} (hL : 0 < L) :
    ∫ t in (0 : ℝ)..L, Real.sin (Real.pi * t / L) ^ 2 = L / 2 := by
  have hc : Real.pi / L ≠ 0 := div_ne_zero Real.pi_ne_zero hL.ne'
  have h : ∫ x in (0 : ℝ)..L, Real.sin (Real.pi / L * x) ^ 2 =
      (Real.pi / L)⁻¹ • ∫ x in Real.pi / L * 0..Real.pi / L * L, Real.sin x ^ 2 :=
    intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hc
  have e : ∀ t, Real.pi * t / L = Real.pi / L * t := fun t => by ring
  simp_rw [e, h, _root_.integral_sin_sq]
  have : Real.pi / L * L = Real.pi := by field_simp
  rw [this, mul_zero, Real.sin_pi, Real.sin_zero, smul_eq_mul]
  field_simp
  ring

/-- The companion integral `∫₀ᴸ cos²(π t / L) dt = L / 2` for `L > 0`, by the same
substitution `x = π t / L`. -/
theorem integral_cos_sq {L : ℝ} (hL : 0 < L) :
    ∫ t in (0 : ℝ)..L, Real.cos (Real.pi * t / L) ^ 2 = L / 2 := by
  have hc : Real.pi / L ≠ 0 := div_ne_zero Real.pi_ne_zero hL.ne'
  have h : ∫ x in (0 : ℝ)..L, Real.cos (Real.pi / L * x) ^ 2 =
      (Real.pi / L)⁻¹ • ∫ x in Real.pi / L * 0..Real.pi / L * L, Real.cos x ^ 2 :=
    intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) hc
  have e : ∀ t, Real.pi * t / L = Real.pi / L * t := fun t => by ring
  simp_rw [e, h, _root_.integral_cos_sq]
  have : Real.pi / L * L = Real.pi := by field_simp
  rw [this, mul_zero, Real.sin_pi, Real.sin_zero, smul_eq_mul]
  field_simp
  ring

/-- **The derivative integral.** For `L > 0` and `f(t) = sin(π t / L)`,
`∫₀ᴸ (f')² dt = (π / L)² ∫₀ᴸ f² dt`.
The page obtains this by integrating by parts with `f(0) = f(L) = 0` and `f'' = −(π/L)² f`.
Here both sides are computed directly: `(f')² = (π/L)² cos²(π t / L)` and the cosine and sine
squares both integrate to `L / 2`. -/
theorem integral_deriv_sq {L : ℝ} (hL : 0 < L) :
    ∫ t in (0 : ℝ)..L, deriv (fun s : ℝ => Real.sin (Real.pi * s / L)) t ^ 2 =
      (Real.pi / L) ^ 2 * ∫ t in (0 : ℝ)..L, Real.sin (Real.pi * t / L) ^ 2 := by
  simp_rw [deriv_sine, mul_pow]
  rw [intervalIntegral.integral_mul_const, integral_cos_sq hL, integral_sin_sq hL, mul_comm]


/-- The derivative of the sine test function is continuous, so its square is integrable. -/
theorem continuous_deriv_sine (L : ℝ) :
    Continuous (fun t => deriv (fun s : ℝ => Real.sin (Real.pi * s / L)) t) := by
  simp_rw [deriv_sine]
  fun_prop

/-- **The model budget.** For any real constants `c` and `k` and `L > 0`,
`∫₀ᴸ (c (f')² − c k f²) dt = (c L / 2) (π² / L² − k)`, with `f(t) = sin(π t / L)`.
With `c = n − 1` this is the index sum of the page when the Ricci curvature is replaced by its
lower bound `(n − 1) k`. -/
theorem integral_model_budget (c k : ℝ) {L : ℝ} (hL : 0 < L) :
    ∫ t in (0 : ℝ)..L, (c * deriv (fun s : ℝ => Real.sin (Real.pi * s / L)) t ^ 2 -
        c * k * Real.sin (Real.pi * t / L) ^ 2) =
      c * L / 2 * (Real.pi ^ 2 / L ^ 2 - k) := by
  have h1 : Continuous (fun t => deriv (fun s : ℝ => Real.sin (Real.pi * s / L)) t ^ 2) :=
    (continuous_deriv_sine L).pow 2
  have h2 : Continuous (fun t : ℝ => Real.sin (Real.pi * t / L) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_sub ((h1.intervalIntegrable 0 L).const_mul c)
      ((h2.intervalIntegrable 0 L).const_mul (c * k)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_deriv_sq hL, integral_sin_sq hL]
  field_simp

/-- **The index sum bound.** Let `ric : ℝ → ℝ` stand for `Ric(T, T)` along a segment of
length `L > 0`, assumed integrable on `[0, L]`, with `Ric(T, T) ≥ (n − 1) k` for `0 < t < L`.
With `f(t) = sin(π t / L)`,
`∫₀ᴸ ((n − 1)(f')² − f² Ric(T, T)) dt ≤ ((n − 1) L / 2)(π² / L² − k)`.
The lower Ricci bound is used in the term with the minus sign, where it is multiplied by
`f² ≥ 0`; the remaining integral is `integral_model_budget`. Integrability of `ric` makes the
left side a genuine integral (otherwise Lean's integral would be the junk value `0`).
No sign condition on `n − 1` or `k` is needed. -/
theorem index_sum_le (n : ℕ) {k L : ℝ} {ric : ℝ → ℝ} (hL : 0 < L)
    (hric : IntervalIntegrable ric MeasureTheory.volume 0 L)
    (hbound : ∀ t ∈ Set.Ioo 0 L, ((n : ℝ) - 1) * k ≤ ric t) :
    ∫ t in (0 : ℝ)..L, (((n : ℝ) - 1) * deriv (fun s : ℝ => Real.sin (Real.pi * s / L)) t ^ 2 -
        Real.sin (Real.pi * t / L) ^ 2 * ric t) ≤
      ((n : ℝ) - 1) * L / 2 * (Real.pi ^ 2 / L ^ 2 - k) := by
  have h1 : Continuous (fun t => deriv (fun s : ℝ => Real.sin (Real.pi * s / L)) t ^ 2) :=
    (continuous_deriv_sine L).pow 2
  have h2 : Continuous (fun t : ℝ => Real.sin (Real.pi * t / L) ^ 2) := by fun_prop
  rw [← integral_model_budget ((n : ℝ) - 1) k hL]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hL.le ?_ ?_ ?_
  · exact ((h1.intervalIntegrable 0 L).const_mul ((n : ℝ) - 1)).sub
      (hric.continuousOn_mul h2.continuousOn)
  · exact ((h1.intervalIntegrable 0 L).const_mul ((n : ℝ) - 1)).sub
      ((h2.intervalIntegrable 0 L).const_mul (((n : ℝ) - 1) * k))
  · intro t ht
    have := mul_le_mul_of_nonneg_left (hbound t ht) (sq_nonneg (Real.sin (Real.pi * t / L)))
    linarith

/-- **The scalar conclusion.** If `c > 0`, `k > 0`, `L > 0` and the budget
`(c L / 2)(π² / L² − k)` is nonnegative, then `k ≤ π² / L²`, that is `L ≤ π / √k`. -/
theorem length_le_of_budget_nonneg {c k L : ℝ} (hc : 0 < c) (hk : 0 < k) (hL : 0 < L)
    (h : 0 ≤ c * L / 2 * (Real.pi ^ 2 / L ^ 2 - k)) : L ≤ Real.pi / Real.sqrt k := by
  have hcL : 0 < c * L / 2 := by positivity
  have h' : k * L ^ 2 ≤ Real.pi ^ 2 := by
    have := (mul_nonneg_iff_of_pos_left hcL).1 h
    rw [sub_nonneg, le_div_iff₀ (by positivity)] at this
    exact this
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  rw [le_div_iff₀ hs]
  have hsq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
  nlinarith [Real.pi_pos, mul_pos hL hs]

/-- **The segment estimate of Bonnet–Myers, scalar part.** Let `n ≥ 2`, `k > 0`, `L > 0`, and
let `ric` (standing for `Ric(T, T)` along a unit speed segment) be integrable on `[0, L]` with
`Ric(T, T) ≥ (n − 1) k` for `0 < t < L`. If the index sum
`∫₀ᴸ ((n − 1)(f')² − f² Ric(T, T)) dt` with `f(t) = sin(π t / L)` is nonnegative, as it is for a
minimizing geodesic, then `L ≤ π / √k`.
The bound `index_sum_le` gives `0 ≤ ((n − 1) L / 2)(π² / L² − k)`; then `n − 1 > 0` (from
`n ≥ 2`) and `L > 0` force `π² / L² ≥ k`. -/
theorem length_le_of_index_sum_nonneg {n : ℕ} {k L : ℝ} {ric : ℝ → ℝ} (hn : 2 ≤ n) (hk : 0 < k)
    (hL : 0 < L) (hric : IntervalIntegrable ric MeasureTheory.volume 0 L)
    (hbound : ∀ t ∈ Set.Ioo 0 L, ((n : ℝ) - 1) * k ≤ ric t)
    (hmin : 0 ≤ ∫ t in (0 : ℝ)..L,
      (((n : ℝ) - 1) * deriv (fun s : ℝ => Real.sin (Real.pi * s / L)) t ^ 2 -
        Real.sin (Real.pi * t / L) ^ 2 * ric t)) :
    L ≤ Real.pi / Real.sqrt k := by
  have hn' : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact length_le_of_budget_nonneg hn' hk hL (hmin.trans (index_sum_le n hL hric hbound))


end RicciFlow.Geometry.Comparison.BonnetMyersSine
