/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Three clocks on a collar

Source: DG Stacks, `geometric-analysis/harmonic-maps/collar.html`
(sections `#three`, `#first-two`, `#log`, `#convex`, `#budget`).

A surface of revolution is written `dr² + a(r)² dθ²`; its neck is the circle `r = 0`, of
length `2π a(0)`. Along the harmonic-map heat flow studied on the page, the radius `r(t)` of
the tracked circle obeys an ODE `r' = -H(r)` with a *force* `H`. The page writes three explicit
clocks, and this file checks the one-variable calculus behind them.

* **Power profiles.** For `k ≥ 1` the profile `a_k(r) = √(1 + r^{2k})` has `a_k(0) = 1`,
  `a_k' = k r^{2k-1}/a_k` (this holds for every `k`) and
  `a_k'' = k r^{2k-2}((2k-1) + (k-1) r^{2k})/a_k³`. At `k = 0` the profile is the constant `√2`,
  since Lean has `0 ^ 0 = 1`. Hence
  `a_k''(0) = 1` for `k = 1` (curvature `-1` at the neck) and `a_k''(0) = 0` for `k ≥ 2`.
* **Power clocks.** `r₁(t) = e^{-t}` solves `r' = -r`; for `k ≥ 2`,
  `r(t) = (1 + 2k(k-1)t)^{-1/(2(k-1))}` solves `r' = -k r^{2k-1}` for `t ≥ 0`
  (`k = 2`: `r₂(t) = (1 + 4t)^{-1/2}`). Half times: `r₁(log 2) = 1/2`, `r₂(3/4) = 1/2`.
* **Logarithmic clock.** With the flat force `H(r) = r³ e^{-1/r²}` (`H(0) = 0`, smooth),
  `r₃(t) = (log(e + 2t))^{-1/2}` solves `r₃' = -H(r₃)` for `t ≥ 0`, with `r₃(0) = 1`,
  `e^{1/r₃²} = e + 2t` and half time `(e⁴ - e)/2`. It decays more slowly than every power:
  `t^α r₃(t) → ∞` for every `α > 0`, although its speed is integrable:
  `∫_T^∞ ds / ((e + 2s) log(e + 2s)^{3/2}) = r₃(T)`.
* **Convexity of the recovered radius.** For `r ≠ 0`,
  `H'(r) = (3r² + 2) e^{-1/r²}` and `H''(r) = (6r + 6/r + 4/r³) e^{-1/r²}`, positive for
  `r > 0`. If `A' = 2H` (for `A = a²`), then `(A H' - H²)' = A H''` for `r ≠ 0`. The displayed
  formula for `H'` holds only on the punctured line: at `r = 0` Lean evaluates
  `(3r² + 2) e^{-1/r²}` to `2`, while the actual derivative of `H` is `0`. So the initial value of
  the numerator must use `A · deriv H - H²` with the actual derivative.

The geometric conclusions drawn on the page from these facts (that `a'' = (A H' - H²)/a³` is
nonnegative, the finite-length theorem and the rate statements) are *not proved here*.
-/

namespace RicciFlow.Analysis.CollarClocks

open Real Filter Topology MeasureTheory Set

/-! ### Power profiles -/

/-- The power profile `a_k(r) = √(1 + r^{2k})` of a surface of revolution
`dr² + a_k(r)² dθ²`; for `k ≥ 1` its neck circle `r = 0` has radius `a_k(0) = 1`. At `k = 0`
the profile is the constant `√2`, since Lean has `0 ^ 0 = 1`. -/
noncomputable def profile (k : ℕ) (r : ℝ) : ℝ := Real.sqrt (1 + r ^ (2 * k))

/-- The radicand `1 + r^{2k}` is positive (the power is even). -/
lemma one_add_pow_pos (k : ℕ) (r : ℝ) : 0 < 1 + r ^ (2 * k) := by
  rw [pow_mul]; positivity

/-- The profile is positive. -/
lemma profile_pos (k : ℕ) (r : ℝ) : 0 < profile k r :=
  Real.sqrt_pos.2 (one_add_pow_pos k r)

/-- First derivative of the power profile: `a_k'(r) = k r^{2k-1} / a_k(r)`, i.e.
`a_k a_k' = k r^{2k-1}` (half the derivative of `a_k² = 1 + r^{2k}`). No hypothesis on `k`
is needed; for `k = 0` both sides vanish. -/
theorem profile_hasDerivAt (k : ℕ) (r : ℝ) :
    HasDerivAt (profile k) ((k : ℝ) * r ^ (2 * k - 1) / profile k r) r := by
  have h := ((hasDerivAt_pow (2 * k) r).const_add 1).sqrt (one_add_pow_pos k r).ne'
  refine h.congr_deriv ?_
  have hs : 0 < √(1 + r ^ (2 * k)) := profile_pos k r
  simp only [profile]
  rw [div_eq_div_iff (mul_pos two_pos hs).ne' hs.ne']
  push_cast
  ring

/-- Second derivative of the power profile, for `k ≥ 1`:
`a_k''(r) = k r^{2k-2} ((2k-1) + (k-1) r^{2k}) / a_k(r)³`. The hypothesis `1 ≤ k` makes the
natural-number exponents `2k-1` and `2k-2` honest (`(2k-1) - 1 = 2k-2`). The calculation
uses `a_k² = 1 + r^{2k}` to clear the inner square root. -/
theorem profileDeriv_hasDerivAt {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    HasDerivAt (fun s => (k : ℝ) * s ^ (2 * k - 1) / profile k s)
      ((k : ℝ) * r ^ (2 * k - 2) * ((2 * (k : ℝ) - 1) + ((k : ℝ) - 1) * r ^ (2 * k))
        / profile k r ^ 3) r := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have e2 : 2 * (m + 1) - 2 = 2 * m := by omega
  have e3 : 2 * (m + 1) = 2 * m + 2 := by omega
  have ha := profile_pos (m + 1) r
  have ha2 : profile (m + 1) r ^ 2 = 1 + r ^ (2 * m + 2) := by
    rw [profile, Real.sq_sqrt (one_add_pow_pos _ _).le, e3]
  have hinv : profile (m + 1) r * (profile (m + 1) r)⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have hd := profile_hasDerivAt (m + 1) r
  have hc := (hasDerivAt_pow (2 * m + 1) r).const_mul ((m + 1 : ℕ) : ℝ)
  rw [e1] at hd ⊢
  rw [e2, e3]
  refine (hc.div hd ha.ne').congr_deriv ?_
  rw [div_eq_div_iff (pow_pos ha 2).ne' (pow_pos ha 3).ne']
  simp only [Nat.add_sub_cancel]
  push_cast
  linear_combination
    (-((m + 1 : ℝ) * r ^ (2 * m + 1) * ((m + 1 : ℝ) * r ^ (2 * m + 1))) * profile (m + 1) r ^ 2)
      * hinv + ((m + 1 : ℝ) * ((2 * m + 1) * r ^ (2 * m)) * profile (m + 1) r ^ 2) * ha2

/-- The second derivative of `a_k` at the neck: `a_k''(0) = 1` for `k = 1` and `0` for
`k ≥ 2`. So the neck of `√(1 + r²)` has Gauss curvature `-a''/a = -1`, while the higher
profiles are flat to second order there. -/
theorem deriv_deriv_profile_zero {k : ℕ} (hk : 1 ≤ k) :
    deriv (deriv (profile k)) 0 = if k = 1 then 1 else 0 := by
  have h1 : deriv (profile k) = fun s => (k : ℝ) * s ^ (2 * k - 1) / profile k s :=
    funext fun s => (profile_hasDerivAt k s).deriv
  rw [h1, (profileDeriv_hasDerivAt hk 0).deriv]
  have hp : profile k 0 = 1 := by
    rw [profile, zero_pow (by omega), add_zero, Real.sqrt_one]
  rcases Nat.lt_or_ge 1 k with h | h
  · have hk1 : k ≠ 1 := by omega
    simp [hk1, zero_pow (by omega : 2 * k - 2 ≠ 0)]
  · obtain rfl : k = 1 := le_antisymm h hk
    rw [hp]
    norm_num

/-! ### Power clocks -/

/-- The exponential clock `r₁(t) = e^{-t}`, the solution of `r' = -r`, `r(0) = 1`. -/
noncomputable def clockExp (t : ℝ) : ℝ := Real.exp (-t)

/-- The exponential clock solves `r₁' = -r₁`. -/
theorem clockExp_hasDerivAt (t : ℝ) : HasDerivAt clockExp (-clockExp t) t := by
  have h := (hasDerivAt_neg t).exp
  refine h.congr_deriv ?_
  simp [clockExp]

/-- Half time of the exponential clock: `r₁(log 2) = 1/2`. -/
theorem clockExp_log_two : clockExp (Real.log 2) = 1 / 2 := by
  rw [clockExp, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- The power clock of order `k`:
`r(t) = (1 + 2k(k-1) t)^{-1/(2(k-1))}`, the solution of `r' = -k r^{2k-1}`, `r(0) = 1`,
for `k ≥ 2` (equivalently `(r^{-2(k-1)})' = 2k(k-1)`). For `k = 1` the formula is junk
(division by zero in the exponent); that case is `clockExp`. -/
noncomputable def clockPow (k : ℕ) (t : ℝ) : ℝ :=
  (1 + 2 * (k : ℝ) * ((k : ℝ) - 1) * t) ^ (-1 / (2 * ((k : ℝ) - 1)))

/-- Every power clock starts at `1`. -/
theorem clockPow_zero (k : ℕ) : clockPow k 0 = 1 := by
  simp [clockPow]

/-- For `k ≥ 2` and `t ≥ 0`, the power clock solves `r' = -k r^{2k-1}`. The hypothesis
`k ≥ 2` makes `k - 1 ≠ 0` (the exponent is defined) and, with `t ≥ 0`, makes the base
`1 + 2k(k-1)t ≥ 1` positive, so the real power rules apply. The decisive identity is
`(-1/(2(k-1))) (2k-1) = -1/(2(k-1)) - 1`. -/
theorem clockPow_hasDerivAt {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (clockPow k) (-(k : ℝ) * clockPow k t ^ (2 * k - 1)) t := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hne : (k : ℝ) - 1 ≠ 0 := by
    have : (0 : ℝ) < k - 1 := by linarith
    exact this.ne'
  have hb : 0 < 1 + 2 * (k : ℝ) * ((k : ℝ) - 1) * t := by
    have : 0 ≤ 2 * (k : ℝ) * ((k : ℝ) - 1) * t :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) ht
    linarith
  have h := (((hasDerivAt_id' t).const_mul (2 * (k : ℝ) * ((k : ℝ) - 1))).const_add 1)
    |>.rpow_const (p := -1 / (2 * ((k : ℝ) - 1))) (Or.inl hb.ne')
  refine h.congr_deriv ?_
  have hexp : -1 / (2 * ((k : ℝ) - 1)) * ((2 * k - 1 : ℕ) : ℝ)
      = -1 / (2 * ((k : ℝ) - 1)) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring
  simp only [clockPow]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, hexp]
  field_simp

/-- The quadratic clock is `r₂(t) = (1 + 4t)^{-1/2}`. -/
theorem clockPow_two (t : ℝ) : clockPow 2 t = (1 + 4 * t) ^ (-1 / 2 : ℝ) := by
  simp only [clockPow]
  norm_num

/-- Half time of the quadratic clock: `r₂(3/4) = 4^{-1/2} = 1/2`. -/
theorem clockPow_two_three_quarters : clockPow 2 (3 / 4) = 1 / 2 := by
  rw [clockPow_two, show (1 : ℝ) + 4 * (3 / 4) = 2 ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
    ← Real.rpow_mul (by norm_num)]
  norm_num [Real.rpow_neg_one]

/-! ### The flat force and the logarithmic clock -/

/-- The flat force `H(r) = r³ e^{-1/r²}`, written with Mathlib's `expNegInvGlue`
(`expNegInvGlue x = e^{-1/x}` for `x > 0` and `0` for `x ≤ 0`), so that `H(0) = 0` and
`H` is smooth with every derivative vanishing at `0`. -/
noncomputable def force (r : ℝ) : ℝ := r ^ 3 * expNegInvGlue (r ^ 2)

/-- The flat force is `C^∞` (`expNegInvGlue.contDiff` composed with `r ↦ r²`). It is not
analytic at `0`. -/
theorem force_contDiff : ContDiff ℝ (⊤ : ℕ∞) force :=
  (contDiff_id.pow 3).mul (expNegInvGlue.contDiff.comp (contDiff_id.pow 2))

/-- Away from `0`, `H(r) = r³ e^{-1/r²}`; `r ≠ 0` gives `r² > 0`, the branch where
`expNegInvGlue (r²) = e^{-1/r²}`. -/
theorem force_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    force r = r ^ 3 * Real.exp (-1 / r ^ 2) := by
  have h2 : 0 < r ^ 2 := lt_of_le_of_ne (sq_nonneg r) (Ne.symm (pow_ne_zero 2 hr))
  simp only [force, expNegInvGlue, not_le.2 h2, ↓reduceIte, neg_div, one_div]

/-- The logarithmic clock `r₃(t) = (log(e + 2t))^{-1/2}`. Its square is `1 / log(e + 2t)`. -/
noncomputable def clockLog (t : ℝ) : ℝ := Real.log (Real.exp 1 + 2 * t) ^ (-1 / 2 : ℝ)

/-- For `t ≥ 0`, `L = log(e + 2t) ≥ log e = 1`. -/
lemma one_le_log_clock {t : ℝ} (ht : 0 ≤ t) : 1 ≤ Real.log (Real.exp 1 + 2 * t) := by
  have h := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ Real.exp 1 + 2 * t)
  rwa [Real.log_exp] at h

/-- The logarithmic clock starts at `r₃(0) = (log e)^{-1/2} = 1`. -/
theorem clockLog_zero : clockLog 0 = 1 := by
  simp [clockLog]

/-- The logarithmic clock is positive for `t ≥ 0` (its base `log(e + 2t) ≥ 1`). -/
theorem clockLog_pos {t : ℝ} (ht : 0 ≤ t) : 0 < clockLog t :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (one_le_log_clock ht)) _

/-- The defining relation `e^{1/r₃²} = e + 2t` of the logarithmic clock, for `t ≥ 0`. -/
theorem exp_one_div_clockLog_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (1 / clockLog t ^ 2) = Real.exp 1 + 2 * t := by
  have hL0 : 0 < Real.log (Real.exp 1 + 2 * t) := lt_of_lt_of_le one_pos (one_le_log_clock ht)
  have he : 0 < Real.exp 1 + 2 * t := by have := Real.exp_pos 1; linarith
  have h : clockLog t ^ 2 = (Real.log (Real.exp 1 + 2 * t))⁻¹ := by
    rw [clockLog, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num [Real.rpow_neg_one]
  rw [h, one_div, inv_inv, Real.exp_log he]

/-- Along the logarithmic clock, `H(r₃(t)) = 1 / ((e + 2t) L^{3/2})` with
`L = log(e + 2t)`, for `t ≥ 0`: `r₃³ = L^{-3/2}` and `e^{-1/r₃²} = e^{-L} = 1/(e + 2t)`. -/
lemma force_clockLog {t : ℝ} (ht : 0 ≤ t) :
    force (clockLog t)
      = 1 / ((Real.exp 1 + 2 * t) * Real.log (Real.exp 1 + 2 * t) ^ (3 / 2 : ℝ)) := by
  have hL0 : 0 < Real.log (Real.exp 1 + 2 * t) := lt_of_lt_of_le one_pos (one_le_log_clock ht)
  rw [force_of_ne_zero (clockLog_pos ht).ne', neg_div, Real.exp_neg, exp_one_div_clockLog_sq ht,
    clockLog, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le,
    show (-1 / 2 : ℝ) * ((3 : ℕ) : ℝ) = -(3 / 2) by norm_num, Real.rpow_neg hL0.le, one_div,
    mul_inv]
  ring

/-- The logarithmic clock solves `r₃' = -H(r₃)` for `t ≥ 0`. Both sides equal
`-1/((e + 2t) L^{3/2})`, `L = log(e + 2t)`: the chain rule gives
`r₃' = -(1/2) L^{-3/2} · 2/(e + 2t)`. The hypothesis `t ≥ 0` gives `e + 2t > 0` and
`L ≥ 1`. -/
theorem clockLog_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt clockLog (-force (clockLog t)) t := by
  have he : 0 < Real.exp 1 + 2 * t := by have := Real.exp_pos 1; linarith
  have hL0 : 0 < Real.log (Real.exp 1 + 2 * t) := lt_of_lt_of_le one_pos (one_le_log_clock ht)
  have hp : 0 < Real.log (Real.exp 1 + 2 * t) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have h := ((((hasDerivAt_id' t).const_mul 2).const_add (Real.exp 1)).log he.ne').rpow_const
    (p := (-1 / 2 : ℝ)) (Or.inl hL0.ne')
  refine h.congr_deriv ?_
  rw [force_clockLog ht, show (-1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num, Real.rpow_neg hL0.le]
  field_simp

/-- Half time of the logarithmic clock:
`r₃((e⁴ - e)/2) = (log e⁴)^{-1/2} = 4^{-1/2} = 1/2`. -/
theorem clockLog_half_time : clockLog ((Real.exp 4 - Real.exp 1) / 2) = 1 / 2 := by
  rw [clockLog, show Real.exp 1 + 2 * ((Real.exp 4 - Real.exp 1) / 2) = Real.exp 4 by ring,
    Real.log_exp, show (4 : ℝ) = 2 ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
    ← Real.rpow_mul (by norm_num)]
  norm_num [Real.rpow_neg_one]

/-- The logarithmic clock decays more slowly than every power: `t^α r₃(t) → ∞` for every
`α > 0`. Proof: for `t ≥ e`, `e + 2t ≤ 3t`, and `log x ≤ x^α/α` gives `L ≤ C t^α` with
`C = 3^α/α`; hence `r₃(t) = L^{-1/2} ≥ C^{-1/2} t^{-α/2}` and
`t^α r₃(t) ≥ C^{-1/2} t^{α/2} → ∞`. -/
theorem tendsto_rpow_mul_clockLog {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t => t ^ α * clockLog t) atTop atTop := by
  set C : ℝ := 3 ^ α / α with hC
  have hC0 : 0 < C := by positivity
  have key : ∀ t : ℝ, Real.exp 1 ≤ t →
      C ^ (-1 / 2 : ℝ) * t ^ (α / 2) ≤ t ^ α * clockLog t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht
    have he : 0 < Real.exp 1 + 2 * t := by have := Real.exp_pos 1; linarith
    have hL0 : 0 < Real.log (Real.exp 1 + 2 * t) :=
      lt_of_lt_of_le one_pos (one_le_log_clock ht0.le)
    have hL : Real.log (Real.exp 1 + 2 * t) ≤ C * t ^ α := by
      calc Real.log (Real.exp 1 + 2 * t) ≤ (Real.exp 1 + 2 * t) ^ α / α :=
            Real.log_le_rpow_div he.le hα
        _ ≤ (3 * t) ^ α / α :=
            div_le_div_of_nonneg_right (Real.rpow_le_rpow he.le (by linarith) hα.le) hα.le
        _ = C * t ^ α := by rw [Real.mul_rpow (by norm_num) ht0.le, hC]; ring
    have h1 : (C * t ^ α) ^ (-1 / 2 : ℝ) ≤ clockLog t :=
      Real.rpow_le_rpow_of_nonpos hL0 hL (by norm_num)
    have h2 : (C * t ^ α) ^ (-1 / 2 : ℝ) = C ^ (-1 / 2 : ℝ) * t ^ (-(α / 2)) := by
      rw [Real.mul_rpow hC0.le (by positivity), ← Real.rpow_mul ht0.le,
        show α * (-1 / 2 : ℝ) = -(α / 2) by ring]
    have h3 : t ^ α * t ^ (-(α / 2)) = t ^ (α / 2) := by
      rw [← Real.rpow_add ht0]
      congr 1
      ring
    calc C ^ (-1 / 2 : ℝ) * t ^ (α / 2)
        = t ^ α * (C ^ (-1 / 2 : ℝ) * t ^ (-(α / 2))) := by rw [← h3]; ring
      _ ≤ t ^ α * clockLog t := by
          rw [← h2]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_rpow_atTop (by positivity : 0 < α / 2)).const_mul_atTop
      (Real.rpow_pos_of_pos hC0 (-1 / 2 : ℝ)))
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with t ht using key t ht

/-- The remaining distance of the logarithmic clock: for `T ≥ 0`,
`∫_T^∞ ds / ((e + 2s) log(e + 2s)^{3/2}) = r₃(T)`. The integrand is the speed `H(r₃(s))`
(`force_clockLog`), the antiderivative is `-r₃`, and `r₃(s) → 0` as `s → ∞`; the integrand
is nonnegative, so it is integrable on `(T, ∞)`. The hypothesis `T ≥ 0` keeps the whole ray
in the region `L ≥ 1` where the clock formulas hold. -/
theorem integral_Ioi_clockLog {T : ℝ} (hT : 0 ≤ T) :
    ∫ s in Ioi T, 1 / ((Real.exp 1 + 2 * s) * Real.log (Real.exp 1 + 2 * s) ^ (3 / 2 : ℝ))
      = clockLog T := by
  have hderiv : ∀ x ∈ Ici T, HasDerivAt (fun s => -clockLog s)
      (1 / ((Real.exp 1 + 2 * x) * Real.log (Real.exp 1 + 2 * x) ^ (3 / 2 : ℝ))) x := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans hT hx
    have h := (clockLog_hasDerivAt hx0).neg
    rw [neg_neg, force_clockLog hx0] at h
    exact h
  have hpos : ∀ x ∈ Ioi T,
      0 ≤ 1 / ((Real.exp 1 + 2 * x) * Real.log (Real.exp 1 + 2 * x) ^ (3 / 2 : ℝ)) := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans hT (le_of_lt hx)
    have he : 0 < Real.exp 1 + 2 * x := by have := Real.exp_pos 1; linarith
    have hL0 : 0 < Real.log (Real.exp 1 + 2 * x) :=
      lt_of_lt_of_le one_pos (one_le_log_clock hx0)
    exact div_nonneg zero_le_one (mul_nonneg he.le (Real.rpow_pos_of_pos hL0 _).le)
  have hlog : Tendsto (fun s : ℝ => Real.log (Real.exp 1 + 2 * s)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left atTop (Real.exp 1) (tendsto_id.const_mul_atTop two_pos))
  have hlim : Tendsto clockLog atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).comp hlog).congr (fun s => ?_)
    simp only [Function.comp_apply, clockLog]
    norm_num
  have hlim' : Tendsto (fun s => -clockLog s) atTop (𝓝 0) := by
    simpa using hlim.neg
  refine (integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim').trans ?_
  ring

/-! ### Convexity of the recovered radius -/

/-- `(-1/s²)' = 2/s³` at `s = r ≠ 0`. -/
lemma hasDerivAt_neg_one_div_sq {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => -1 / s ^ 2) (2 / r ^ 3) r := by
  have h := (hasDerivAt_const r (-1 : ℝ)).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr)
  refine h.congr_deriv ?_
  rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hr)) (pow_ne_zero 3 hr)]
  norm_num
  ring

/-- First derivative of the flat force away from `0`:
`H'(r) = (3r² + 2) e^{-1/r²}` (from `3r² e^{-1/r²} + r³ · (2/r³) e^{-1/r²}`). On the open
set `r ≠ 0` the force agrees with `r³ e^{-1/r²}`. -/
theorem force_hasDerivAt {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt force ((3 * r ^ 2 + 2) * Real.exp (-1 / r ^ 2)) r := by
  have hev : force =ᶠ[𝓝 r] fun s => s ^ 3 * Real.exp (-1 / s ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs using force_of_ne_zero hs
  have h := (hasDerivAt_pow 3 r).mul (hasDerivAt_neg_one_div_sq hr).exp
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp
  norm_num
  ring

/-- Second derivative of the flat force away from `0`:
`((3r² + 2) e^{-1/r²})' = (6r + 6/r + 4/r³) e^{-1/r²}`
(from `6r e^{-1/r²} + (3r² + 2)(2/r³) e^{-1/r²}`). -/
theorem forceDeriv_hasDerivAt {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s => (3 * s ^ 2 + 2) * Real.exp (-1 / s ^ 2))
      ((6 * r + 6 / r + 4 / r ^ 3) * Real.exp (-1 / r ^ 2)) r := by
  have h := (((hasDerivAt_pow 2 r).const_mul 3).add_const 2).mul
    (hasDerivAt_neg_one_div_sq hr).exp
  refine h.congr_deriv ?_
  field_simp
  norm_num
  ring

/-- For `r > 0`, `H''(r) = (6r + 6/r + 4/r³) e^{-1/r²} > 0`: the force is strictly convex on
`(0, ∞)`. -/
theorem forceSecond_pos {r : ℝ} (hr : 0 < r) :
    0 < (6 * r + 6 / r + 4 / r ^ 3) * Real.exp (-1 / r ^ 2) := by
  positivity

/-- The convexity identity. Let `A` be any function with `A'(r) = 2H(r)` at a point
`r ≠ 0` (for the recovered profile, `A = a²` and `a a' = H`). Then
`(A H' - H²)'(r) = A(r) H''(r)`: the terms `2H H'` cancel. Here `H'` is the displayed formula
`(3r² + 2) e^{-1/r²}`, valid only for `r ≠ 0`; at `r = 0` it evaluates to `2` in Lean, while
`deriv H 0 = 0`. On the page this, with `H'' > 0`, `A > 0` and the value `0` at `r = 0` of the
numerator `A · deriv H - H²` (with the actual derivative), gives `A H' - H² ≥ 0`, hence
`a'' = (A H' - H²)/a³ ≥ 0`; those consequences are not proved here. -/
theorem convexity_numerator_hasDerivAt {A : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hA : HasDerivAt A (2 * force r) r) :
    HasDerivAt (fun s => A s * ((3 * s ^ 2 + 2) * Real.exp (-1 / s ^ 2)) - force s ^ 2)
      (A r * ((6 * r + 6 / r + 4 / r ^ 3) * Real.exp (-1 / r ^ 2))) r := by
  have h := (hA.mul (forceDeriv_hasDerivAt hr)).sub ((force_hasDerivAt hr).pow 2)
  refine h.congr_deriv ?_
  norm_num

end RicciFlow.Analysis.CollarClocks
