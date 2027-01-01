/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! # The heat trace of a flat torus and Weyl's short-time limit

Source: Geometric Analysis, Harmonic functions, *Weyl's law*
(`/threetheorems/geometric-analysis/harmonic-functions/weyl.html`).

On the circle `ℝ/2πℤ` the Laplacian `−d²/dx²` has eigenfunctions `e^{ikx}`, `k ∈ ℤ`, with
eigenvalues `k²`. Its heat trace is therefore the theta series
`Θ(t) = Σ_{k∈ℤ} e^{−k² t}`, `t > 0`. On the flat torus `ℝⁿ/(2πℤ)ⁿ` the eigenfunctions are
`e^{i⟨k,x⟩}`, `k ∈ ℤⁿ`, with eigenvalues `|k|² = k₁² + ⋯ + kₙ²`, so the heat trace factors as
`Σ_{k∈ℤⁿ} e^{−|k|² t} = Θ(t)ⁿ`. We use this factored form.

* `heat_trace_inversion` (theta inversion): for `t > 0`,
  `Σ_k e^{−k² t} = √(π/t) · Σ_k e^{−π² k²/t}`.
  This is Poisson summation for the Gaussian, Mathlib's `Real.tsum_exp_neg_mul_int_sq` at
  `a = t/π`. In the notation `θ(τ) = Σ e^{πiτk²}` of `jacobiTheta` it is
  `θ(−1/τ) = (−iτ)^{1/2} θ(τ)` at `τ = it/π`, since then `−iτ = t/π` and `−1/τ = iπ/t`.
* `heat_trace_sub_one_bounds`: for `s > 0`,
  `0 ≤ Σ_k e^{−k² s} − 1 ≤ 2e^{−s}/(1 − e^{−s})` (compare `k² ≥ |k|` with a geometric series).
* `heat_trace_error`: for `t > 0`, `0 ≤ √(t/π) Θ(t) − 1 ≤ 2e^{−π²/t}/(1 − e^{−π²/t})`.
  The error is exponentially small as `t → 0⁺`.
* `sqrt_mul_heat_trace_tendsto`: `√t · Θ(t) → √π` as `t → 0⁺`.
* `torus_heat_trace_weyl` (Weyl's short-time asymptotics on the flat torus):
  `t^{n/2} Θ(t)ⁿ → π^{n/2}` as `t → 0⁺`. Here
  `π^{n/2} = (2π)ⁿ/(4π)^{n/2} = Vol(ℝⁿ/(2πℤ)ⁿ)/(4π)^{n/2}`, the Weyl coefficient.
-/

namespace RicciFlow.Analysis.TorusHeatTrace

open Real Filter Topology

/-- **Theta inversion for the heat trace of the circle `ℝ/2πℤ`.** For `t > 0`,
`Σ_{k∈ℤ} e^{−k² t} = √(π/t) · Σ_{k∈ℤ} e^{−π² k²/t}`.

The left side is the heat trace of `−d²/dx²` on the circle of length `2π` (eigenvalues `k²`).
Proof: Poisson summation for the Gaussian (`Real.tsum_exp_neg_mul_int_sq`) at `a = t/π`, which
uses `t > 0`. Then `−π a k² = −k² t`, `−π/a = −π²/t` and `1/a^{1/2} = √(π/t)`. -/
theorem heat_trace_inversion {t : ℝ} (ht : 0 < t) :
    ∑' k : ℤ, exp (-(k : ℝ) ^ 2 * t) =
      √(π / t) * ∑' k : ℤ, exp (-π ^ 2 * (k : ℝ) ^ 2 / t) := by
  have ha : 0 < t / π := div_pos ht pi_pos
  have h := Real.tsum_exp_neg_mul_int_sq ha
  have hroot : (1 : ℝ) / (t / π) ^ (1 / 2 : ℝ) = √(π / t) := by
    rw [← sqrt_eq_rpow, one_div, ← sqrt_inv, inv_div]
  rw [hroot] at h
  have hl : ∀ k : ℤ, -π * (t / π) * (k : ℝ) ^ 2 = -(k : ℝ) ^ 2 * t := fun k => by
    field_simp
  have hr : ∀ k : ℤ, -π / (t / π) * (k : ℝ) ^ 2 = -π ^ 2 * (k : ℝ) ^ 2 / t := fun k => by
    field_simp
  simp only [hl, hr] at h
  exact h

/-- The terms `e^{−k² s}`, `k ∈ ℤ`, are summable for `s > 0`, and the sum of those with `k ≠ 0`
is at most `2e^{−s}/(1 − e^{−s})`: on `k = ±(n+1)` the term is `e^{−(n+1)² s} ≤ e^{−s}(e^{−s})ⁿ`
because `(n+1)² ≥ n + 1`. Here `s > 0` gives `e^{−s} < 1`. -/
theorem hasSum_heat_trace_le {s : ℝ} (hs : 0 < s) :
    ∃ A : ℝ, HasSum (fun k : ℤ => exp (-(k : ℝ) ^ 2 * s)) (A + 1 + A) ∧ 0 ≤ A ∧
      A ≤ exp (-s) / (1 - exp (-s)) := by
  set q := exp (-s) with hq
  have hq0 : 0 ≤ q := (exp_pos _).le
  have hq1 : q < 1 := by rw [hq, ← exp_zero]; exact exp_lt_exp.mpr (by linarith)
  set h : ℕ → ℝ := fun n => exp (-((n : ℝ) + 1) ^ 2 * s) with hh
  have hle : ∀ n : ℕ, h n ≤ q * q ^ n := by
    intro n
    rw [← pow_succ', hq, ← exp_nat_mul]
    apply exp_le_exp.mpr
    have h1 : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    push_cast
    nlinarith
  have hnn : ∀ n : ℕ, 0 ≤ h n := fun n => (exp_pos _).le
  have hgeo : Summable fun n : ℕ => q * q ^ n :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left q
  have hsum : Summable h := Summable.of_nonneg_of_le hnn hle hgeo
  refine ⟨∑' n, h n, ?_, tsum_nonneg hnn, ?_⟩
  · have h1 : HasSum (fun n : ℕ => exp (-(((n : ℤ) + 1 : ℤ) : ℝ) ^ 2 * s)) (∑' n, h n) := by
      convert hsum.hasSum using 2 with n
      simp only [hh]; congr 1; push_cast; ring
    have h2 : HasSum (fun n : ℕ => exp (-((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2 * s)) (∑' n, h n) := by
      convert hsum.hasSum using 2 with n
      simp only [hh]; congr 1; push_cast; ring
    have := HasSum.of_add_one_of_neg_add_one (f := fun k : ℤ => exp (-(k : ℝ) ^ 2 * s)) h1 h2
    convert this using 2
    simp
  · calc ∑' n, h n ≤ ∑' n : ℕ, q * q ^ n := hsum.tsum_le_tsum hle hgeo
      _ = q / (1 - q) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

/-- **Two-sided bound for the theta series.** For `s > 0`,
`0 ≤ Σ_{k∈ℤ} e^{−k² s} − 1 ≤ 2e^{−s}/(1 − e^{−s})`.

The term `k = 0` equals `1` and all terms are positive, which gives the lower bound. The upper
bound sums `e^{−(n+1)² s} ≤ e^{−(n+1)s}` over `k = ±(n+1)` (`hasSum_heat_trace_le`); `s > 0`
makes the geometric ratio `e^{−s}` less than `1`. -/
theorem heat_trace_sub_one_bounds {s : ℝ} (hs : 0 < s) :
    0 ≤ ∑' k : ℤ, exp (-(k : ℝ) ^ 2 * s) - 1 ∧
      ∑' k : ℤ, exp (-(k : ℝ) ^ 2 * s) - 1 ≤ 2 * exp (-s) / (1 - exp (-s)) := by
  obtain ⟨A, hA, hA0, hA1⟩ := hasSum_heat_trace_le hs
  rw [hA.tsum_eq]
  refine ⟨by linarith, ?_⟩
  rw [mul_div_assoc]
  linarith

/-- **Explicit short-time error for the heat trace of the circle.** For `t > 0`,
`0 ≤ √(t/π) · Σ_k e^{−k² t} − 1 ≤ 2e^{−π²/t}/(1 − e^{−π²/t})`.

By `heat_trace_inversion`, `√(t/π) · Σ_k e^{−k² t} = Σ_k e^{−k² (π²/t)}`, since
`√(t/π) √(π/t) = 1`. Then apply `heat_trace_sub_one_bounds` at `s = π²/t > 0`. -/
theorem heat_trace_error {t : ℝ} (ht : 0 < t) :
    0 ≤ √(t / π) * ∑' k : ℤ, exp (-(k : ℝ) ^ 2 * t) - 1 ∧
      √(t / π) * ∑' k : ℤ, exp (-(k : ℝ) ^ 2 * t) - 1 ≤
        2 * exp (-(π ^ 2 / t)) / (1 - exp (-(π ^ 2 / t))) := by
  have hs : 0 < π ^ 2 / t := div_pos (pow_pos pi_pos 2) ht
  have key : √(t / π) * ∑' k : ℤ, exp (-(k : ℝ) ^ 2 * t) =
      ∑' k : ℤ, exp (-(k : ℝ) ^ 2 * (π ^ 2 / t)) := by
    rw [heat_trace_inversion ht, ← mul_assoc, ← sqrt_mul (div_pos ht pi_pos).le,
      div_mul_div_comm, mul_comm t π, div_self (mul_pos pi_pos ht).ne', sqrt_one, one_mul]
    congr 1 with k
    ring_nf
  rw [key]
  exact heat_trace_sub_one_bounds hs

/-- `√(t/π) · Σ_k e^{−k² t} → 1` as `t → 0⁺`: squeeze between `1` and
`1 + 2q/(1 − q)` with `q = e^{−π²/t} → 0` (`heat_trace_error`). -/
theorem tendsto_normalized_heat_trace :
    Tendsto (fun t : ℝ => √(t / π) * ∑' k : ℤ, exp (-(k : ℝ) ^ 2 * t)) (𝓝[>] 0) (𝓝 1) := by
  have hq : Tendsto (fun t : ℝ => exp (-(π ^ 2 / t))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => π ^ 2 / t) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using
        tendsto_inv_nhdsGT_zero.const_mul_atTop (pow_pos pi_pos 2)
    exact tendsto_exp_neg_atTop_nhds_zero.comp h1
  have hup : Tendsto (fun t : ℝ => 1 + 2 * exp (-(π ^ 2 / t)) / (1 - exp (-(π ^ 2 / t))))
      (𝓝[>] 0) (𝓝 1) := by
    have := tendsto_const_nhds (x := (1 : ℝ)) |>.add
      ((hq.const_mul 2).div (tendsto_const_nhds.sub hq) (by norm_num : (1 : ℝ) - 0 ≠ 0))
    simpa using this
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hpos] with t ht
    linarith [(heat_trace_error ht).1]
  · filter_upwards [hpos] with t ht
    linarith [(heat_trace_error ht).2]

/-- **One-dimensional Weyl limit.** `√t · Σ_{k∈ℤ} e^{−k² t} → √π` as `t → 0⁺`.

Write `√t = √π · √(t/π)` (valid for `t > 0`) and use `tendsto_normalized_heat_trace`. -/
theorem sqrt_mul_heat_trace_tendsto :
    Tendsto (fun t : ℝ => √t * ∑' k : ℤ, exp (-(k : ℝ) ^ 2 * t)) (𝓝[>] 0) (𝓝 (√π)) := by
  have h := tendsto_normalized_heat_trace.const_mul (√π)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [← mul_assoc, ← sqrt_mul pi_pos.le, mul_div_cancel₀ t pi_pos.ne']

/-- **Weyl's short-time asymptotics for the flat torus `ℝⁿ/(2πℤ)ⁿ`.** With heat trace
`Σ_{k∈ℤⁿ} e^{−|k|² t} = (Σ_{k∈ℤ} e^{−k² t})ⁿ`,
`t^{n/2} · (Σ_{k∈ℤ} e^{−k² t})ⁿ → π^{n/2}` as `t → 0⁺`.

The limit is `π^{n/2} = (2π)ⁿ/(4π)^{n/2} = Vol/(4π)^{n/2}`. Proof: for `t ≥ 0`,
`t^{n/2} = (√t)ⁿ`, so the expression is `(√t · Σ e^{−k² t})ⁿ`; take the `n`th power of
`sqrt_mul_heat_trace_tendsto`. -/
theorem torus_heat_trace_weyl (n : ℕ) :
    Tendsto (fun t : ℝ => t ^ ((n : ℝ) / 2) * (∑' k : ℤ, exp (-(k : ℝ) ^ 2 * t)) ^ n)
      (𝓝[>] 0) (𝓝 (π ^ ((n : ℝ) / 2))) := by
  have hpow : ∀ x : ℝ, 0 ≤ x → x ^ ((n : ℝ) / 2) = (√x) ^ n := fun x hx => by
    rw [sqrt_eq_rpow, ← rpow_mul_natCast hx, one_div, inv_mul_eq_div]
  have h := sqrt_mul_heat_trace_tendsto.pow n
  rw [← hpow π pi_pos.le] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [hpow t ht.le, mul_pow]

end RicciFlow.Analysis.TorusHeatTrace
