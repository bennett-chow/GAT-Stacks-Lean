/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib

/-!
# Scalar steps in a lower bound for slow convergence

Source: Differential Geometry Stacks Project, Geometric Analysis, Harmonic Maps,
"A lower bound for slow convergence" (`geometric-analysis/harmonic-maps/slow.html`).

The page studies a harmonic map heat flow `u(t)` converging to an energy-minimizing harmonic
map `f` with limiting logarithmic rate zero. Its notation: `S = ‖∂ₜu‖₂` is the speed,
`a = ‖log_f u‖₂` is the `L²` distance to `f`, and `G = E(u) - E(f) ≥ 0` is the energy excess.
The geometric part of the argument (transport, second variation, the trial maps
`f_s = exp_f(sW)`, compactness of the set of unit null fields) is **not proved here**.
This file proves the scalar steps on which that argument rests, each as a statement about real
numbers, real sequences or real functions of one variable.

* `speed_le_of_energy` (section `#theorem`, displayed estimate in item `#result`):
  if `0 ≤ G`, `a > 0` and `G + a S ≤ C a⁴`, then `S ≤ C a³`.
* `lower_bound_of_speed_bound` (section `#rate`): for `T ≤ t`, let `a` be positive and
  continuous on `[T, t]`, with `a' ≥ -C a³` on `(T, t)` (which follows from `|a'| ≤ C a³`). Then
  `a(t) ≥ 1 / √(a(T)⁻² + 2C(t - T))`. The proof integrates `(a⁻²)' = -2 a⁻³ a' ≤ 2C`.
* `logDecay_one_sided` (fold-out `#powers` inside section `#theorem`): the function
  `a(t) = 1 / log(t + e)` is positive for `t ≥ 0`, tends to `0`, satisfies
  `|a'(t)| / a(t)³ = log(t + e) / (t + e) ≤ 1/e`, and yet `√t · a(t) → ∞`. So a bound
  `|a'| ≤ C a³` alone gives no upper bound of order `t^{-1/2}`.
* `iteratedDeriv_three_eq_zero` and `sub_le_mul_pow_four` (section `#flat`, displayed estimate in
  figure `#fourth`): for a `C³` function `h` of one real variable with a local minimum at `0`
  and `h''(0) = 0`, the third derivative at `0` vanishes; and for a `C⁴` function `h` with a local
  minimum at `0` and `h''(0) = 0`, a bound `h⁗ ≤ 24 C` on `[-δ, δ]` gives `h(s) - h(0) ≤ C s⁴`
  there. On the page `h(s) = E(exp_f(sW))` for a unit null field `W`.
* `pairing_le_neg` (section `#test`): with `s = -4a`, `⟨X, W⟩ ≥ 3/4` and the two other terms of
  absolute value at most `a`, the pairing is at most `a - 3a + a = -a`.
* `limit_eq_zero_of_quartic_bound` (section `#direction`): if `G = ½ a² q + O(a³)` with
  `0 ≤ G ≤ C a⁴`, `a → 0⁺` and `q → q₀`, then `q₀ = 0`. On the page `q = Q_f(Z)` and this gives
  `Q_f(Z_*) = 0`.
-/

namespace RicciFlow.Analysis.SlowDecayScalarSteps

open Filter Topology

/-! ### Speed from the energy estimate -/

/-- **Speed from energy** (section `#theorem`, item `#result`). Let `G` be the energy excess,
`a` the `L²` distance to the limit and `S` the speed. If `G ≥ 0`, `a > 0` and
`G + a S ≤ C a⁴`, then `S ≤ C a³`.

The hypothesis `0 ≤ G` drops `G` from the left side, leaving `a S ≤ C a⁴`; then `a > 0` lets us
divide by `a`. Without `G ≥ 0` the conclusion fails: `G = -1`, `a = 1`, `S = 10`, `C = 9`. -/
theorem speed_le_of_energy {G a S C : ℝ} (hG : 0 ≤ G) (ha : 0 < a)
    (h : G + a * S ≤ C * a ^ 4) : S ≤ C * a ^ 3 := by
  have h4 : C * a ^ 4 = a * (C * a ^ 3) := by ring
  have haS : a * S ≤ a * (C * a ^ 3) := by linarith
  exact le_of_mul_le_mul_left haS ha

/-! ### Integration of the speed bound -/

/-- **Lower bound from the speed bound** (section `#rate`). For `T ≤ t`, let `a` be positive
and continuous on `[T, t]` with derivative `a'` on `(T, t)`, and suppose `a' ≥ -C a³` there
(this follows from `|a'| ≤ C a³`, the bound used on the page). Then
`a(t) ≥ 1 / √(a(T)⁻² + 2C(t - T))`.

Proof: `(a⁻²)' = -2 a⁻³ a' ≤ 2C`, so `s ↦ a(s)⁻² - 2Cs` is antitone on `[T, t]`; hence
`a(t)⁻² ≤ a(T)⁻² + 2C(t - T)`, and taking inverse square roots gives the claim. No sign
condition on `C` is needed. The bound is an equality for the solution
`a(s) = (a(T)⁻² + 2C(s - T))^{-1/2}` of `a' = -C a³` (not proved here). -/
theorem lower_bound_of_speed_bound (a a' : ℝ → ℝ) {T t C : ℝ} (hTt : T ≤ t)
    (hcont : ContinuousOn a (Set.Icc T t)) (hderiv : ∀ s ∈ Set.Ioo T t, HasDerivAt a (a' s) s)
    (hpos : ∀ s ∈ Set.Icc T t, 0 < a s) (hbound : ∀ s ∈ Set.Ioo T t, -(C * a s ^ 3) ≤ a' s) :
    1 / Real.sqrt (a T ^ (-2 : ℤ) + 2 * C * (t - T)) ≤ a t := by
  have hanti : AntitoneOn (fun s => (a s * a s)⁻¹ - s * (2 * C)) (Set.Icc T t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc T t)
      (f' := fun s => -(a' s * a s + a s * a' s) / (a s * a s) ^ 2 - 2 * C) ?_ ?_ ?_
    · refine ((hcont.mul hcont).inv₀ fun s hs => ?_).sub
        (continuousOn_id.mul continuousOn_const)
      exact (mul_pos (hpos s hs) (hpos s hs)).ne'
    · intro x hx
      rw [interior_Icc] at hx
      have hax : 0 < a x := hpos x (Set.Ioo_subset_Icc_self hx)
      have hd := (((hderiv x hx).mul (hderiv x hx)).inv (mul_pos hax hax).ne').sub
        (hasDerivAt_mul_const (2 * C))
      exact hd.hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hax : 0 < a x := hpos x (Set.Ioo_subset_Icc_self hx)
      have hb := mul_le_mul_of_nonneg_left (hbound x hx) (by positivity : (0 : ℝ) ≤ 2 * a x)
      rw [sub_nonpos, div_le_iff₀ (by positivity)]
      nlinarith
  have hmono := hanti ⟨le_rfl, hTt⟩ ⟨hTt, le_rfl⟩ hTt
  simp only at hmono
  have hzpow : a T ^ (-2 : ℤ) = (a T * a T)⁻¹ := by rw [zpow_neg, zpow_two]
  have hle : (a t * a t)⁻¹ ≤ a T ^ (-2 : ℤ) + 2 * C * (t - T) := by rw [hzpow]; linarith
  have hat : 0 < a t := hpos t ⟨hTt, le_rfl⟩
  have h1 : 1 / a t ≤ Real.sqrt (a T ^ (-2 : ℤ) + 2 * C * (t - T)) := by
    rw [show 1 / a t = Real.sqrt ((a t * a t)⁻¹) by
      rw [Real.sqrt_inv, Real.sqrt_mul_self hat.le, one_div]]
    exact Real.sqrt_le_sqrt hle
  calc 1 / Real.sqrt (a T ^ (-2 : ℤ) + 2 * C * (t - T)) ≤ 1 / (1 / a t) :=
        one_div_le_one_div_of_le (by positivity) h1
    _ = a t := one_div_one_div _

/-! ### The speed bound gives only one side -/

/-- The scalar example `a(t) = 1 / log(t + e)` of fold-out `#powers`. For `t ≥ 0` it is positive,
since `log(t + e) ≥ log e = 1`. -/
noncomputable def logDecay (t : ℝ) : ℝ := 1 / Real.log (t + Real.exp 1)

/-- For `t ≥ 0`, `log(t + e) ≥ 1`. -/
theorem one_le_log_add_exp_one {t : ℝ} (ht : 0 ≤ t) : 1 ≤ Real.log (t + Real.exp 1) :=
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (t + Real.exp 1) := Real.log_le_log (Real.exp_pos 1) (by linarith)

/-- For `x > 0`, `log x / x ≤ e⁻¹`. This is `log(x/e) ≤ x/e - 1`, a case of `log y ≤ y - 1`. -/
theorem log_div_self_le_exp_neg_one {x : ℝ} (hx : 0 < x) : Real.log x / x ≤ Real.exp (-1) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  rw [Real.exp_neg, div_le_iff₀ hx]
  have hxe : x / Real.exp 1 = (Real.exp 1)⁻¹ * x := by ring
  linarith

/-- **The speed bound gives only one side** (fold-out `#powers` inside section `#theorem`). The
function `a(t) = 1 / log(t + e)` (`logDecay`) is positive for `t ≥ 0` and tends to `0`; for
`t ≥ 0` its derivative satisfies `|a'(t)| / a(t)³ = log(t + e) / (t + e)`, and this is at most
`e⁻¹` (with equality at `t = 0`), so `|a'| ≤ e⁻¹ a³` on `[0, ∞)`. Yet `√t · a(t) → ∞`.
Hence a bound `|a'| ≤ C a³` alone gives no upper bound of order `t^{-1/2}`. -/
theorem logDecay_one_sided :
    (∀ t : ℝ, 0 ≤ t → 0 < logDecay t) ∧ Tendsto logDecay atTop (𝓝 0) ∧
      (∀ t : ℝ, 0 ≤ t → |deriv logDecay t| / logDecay t ^ 3 =
        Real.log (t + Real.exp 1) / (t + Real.exp 1)) ∧
      (∀ t : ℝ, 0 ≤ t → Real.log (t + Real.exp 1) / (t + Real.exp 1) ≤ Real.exp (-1)) ∧
      Tendsto (fun t => Real.sqrt t * logDecay t) atTop atTop := by
  have hshift : Tendsto (fun t : ℝ => t + Real.exp 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hlog : Tendsto (fun t => Real.log (t + Real.exp 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp hshift
  refine ⟨fun t ht => ?_, ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · have := one_le_log_add_exp_one ht
    exact one_div_pos.mpr (by linarith)
  · exact (tendsto_inv_atTop_zero.comp hlog).congr fun t => by simp [logDecay]
  · have hx : 0 < t + Real.exp 1 := by positivity
    have hL : 0 < Real.log (t + Real.exp 1) := by
      have := one_le_log_add_exp_one ht
      linarith
    have hLd : HasDerivAt (fun y => Real.log (y + Real.exp 1)) (1 / (t + Real.exp 1)) t := by
      simpa using ((hasDerivAt_id t).add_const (Real.exp 1)).log hx.ne'
    have hfun : logDecay = fun y => (Real.log (y + Real.exp 1))⁻¹ :=
      funext fun y => one_div _
    have hd : HasDerivAt logDecay
        (-(1 / (t + Real.exp 1)) / Real.log (t + Real.exp 1) ^ 2) t := by
      rw [hfun]
      exact hLd.inv hL.ne'
    rw [hd.deriv, show logDecay t = 1 / Real.log (t + Real.exp 1) from rfl, abs_div, abs_neg,
      abs_of_pos (one_div_pos.mpr hx), abs_of_pos (pow_pos hL 2)]
    have hL0 := hL.ne'
    have hx0 := hx.ne'
    field_simp
  · exact log_div_self_le_exp_neg_one (by positivity)
  · have hR : Tendsto (fun t => Real.log (t + Real.exp 1) ^ 2 / (1 * (t + Real.exp 1) + 0))
        atTop (𝓝 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hshift
    have hR' : Tendsto (fun t => Real.log (t + Real.exp 1) ^ 2 / (1 * (t + Real.exp 1) + 0))
        atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hR, ?_⟩
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hL1 := one_le_log_add_exp_one ht
      have hL : 0 < Real.log (t + Real.exp 1) := by linarith
      exact div_pos (pow_pos hL 2) (by positivity)
    have hU : Tendsto (fun t => t / Real.log (t + Real.exp 1) ^ 2) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_
        ((tendsto_inv_nhdsGT_zero.comp hR').const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with t ht
      have hL : 0 < Real.log (t + Real.exp 1) ^ 2 := by
        have := one_le_log_add_exp_one ((Real.exp_pos 1).le.trans ht)
        exact pow_pos (by linarith) 2
      simp only [Function.comp_apply, inv_div]
      rw [show 1 / 2 * ((1 * (t + Real.exp 1) + 0) / Real.log (t + Real.exp 1) ^ 2) =
        ((t + Real.exp 1) / 2) / Real.log (t + Real.exp 1) ^ 2 by ring]
      exact (div_le_div_iff_of_pos_right hL).mpr (by linarith)
    refine (Real.tendsto_sqrt_atTop.comp hU).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hL : 0 < Real.log (t + Real.exp 1) := by
      have := one_le_log_add_exp_one ht
      linarith
    simp only [Function.comp_apply]
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hL.le, logDecay, mul_one_div]

/-! ### Flatness of a null direction -/

/-- Taylor's formula at `0` with Lagrange remainder for a function whose derivatives of orders
`1, …, n` vanish at `0`: for `s ≠ 0` there is `ξ` strictly between `0` and `s` with
`h(s) - h(0) = h⁽ⁿ⁺¹⁾(ξ) sⁿ⁺¹ / (n + 1)!`. -/
theorem sub_eq_taylor_remainder_of_flat (h : ℝ → ℝ) (n : ℕ) (hh : ContDiff ℝ (n + 1 : ℕ) h)
    (hz : ∀ k, 1 ≤ k → k ≤ n → iteratedDeriv k h 0 = 0) {s : ℝ} (hs : s ≠ 0) :
    ∃ ξ ∈ Set.uIoo 0 s,
      h s - h 0 = iteratedDeriv (n + 1) h ξ * s ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hh' : ContDiff ℝ ((n : WithTop ℕ∞) + 1) h := by exact_mod_cast hh
  obtain ⟨ξ, hξ, hT⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := 0) (x := s) hs.symm hh'.contDiffOn
  refine ⟨ξ, hξ, ?_⟩
  have hpoly : taylorWithinEval h n (Set.uIcc 0 s) 0 s = h 0 := by
    rw [taylor_within_apply, Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp
    · intro k hk
      rw [Finset.mem_range] at hk
      have hk' : ContDiffAt ℝ (k + 1 : ℕ) h 0 :=
        (hh.of_le (by exact_mod_cast (by omega : k + 1 ≤ n + 1))).contDiffAt
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hs.symm) hk'
        Set.left_mem_uIcc, hz (k + 1) (by omega) (by omega), smul_zero]
  rw [hpoly, sub_zero] at hT
  exact hT

/-- A point strictly between `0` and `s` is smaller than `s` in absolute value. -/
theorem abs_lt_of_mem_uIoo {s ξ : ℝ} (h : ξ ∈ Set.uIoo 0 s) : |ξ| < |s| := by
  rcases le_total 0 s with hs | hs
  · rw [Set.uIoo_of_le hs] at h
    rw [abs_of_pos h.1, abs_of_pos (h.1.trans h.2)]
    exact h.2
  · rw [Set.uIoo_of_ge hs] at h
    rw [abs_of_neg h.2, abs_of_neg (h.1.trans h.2)]
    linarith [h.1]

/-- **A null direction has vanishing third derivative** (section `#flat`). Let `h` be `C³` with a
local minimum at `0` and `h''(0) = 0`. Then `h'''(0) = 0`.

The minimum gives `h'(0) = 0`. Taylor's formula then reads `h(s) - h(0) = h'''(ξ) s³ / 6` with
`ξ` between `0` and `s`. If `h'''(0) ≠ 0`, continuity keeps `h'''(ξ)` of the same sign for small
`|s|`, and choosing the sign of `s` opposite to it gives `h(s) < h(0)`, contradicting the local
minimum. The example `h(s) = s³` (no local minimum, `h'''(0) = 6`) shows the minimum is needed. -/
theorem iteratedDeriv_three_eq_zero (h : ℝ → ℝ) (hh : ContDiff ℝ 3 h) (hmin : IsLocalMin h 0)
    (h2 : iteratedDeriv 2 h 0 = 0) : iteratedDeriv 3 h 0 = 0 := by
  have hz : ∀ k, 1 ≤ k → k ≤ 2 → iteratedDeriv k h 0 = 0 := by
    intro k hk1 hk2
    interval_cases k
    · rw [iteratedDeriv_one]
      exact hmin.deriv_eq_zero
    · exact h2
  have hcont : Continuous (iteratedDeriv 3 h) := hh.continuous_iteratedDeriv 3 le_rfl
  by_contra hne
  have hsign : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < iteratedDeriv 3 h x * iteratedDeriv 3 h 0 := by
    have hlim : Tendsto (fun x => iteratedDeriv 3 h x * iteratedDeriv 3 h 0) (𝓝 0)
        (𝓝 (iteratedDeriv 3 h 0 * iteratedDeriv 3 h 0)) := (hcont.tendsto 0).mul_const _
    exact hlim.eventually (lt_mem_nhds (mul_self_pos.mpr hne))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hsign.and hmin)
  have key : ∀ s : ℝ, s ≠ 0 → |s| < ε → iteratedDeriv 3 h 0 * s ^ 3 < 0 → False := by
    intro s hs0 hsε hprod
    have hh3 : ContDiff ℝ (2 + 1 : ℕ) h := by exact_mod_cast hh
    obtain ⟨ξ, hξ, hT⟩ := sub_eq_taylor_remainder_of_flat h 2 hh3 hz hs0
    have hξε : dist ξ 0 < ε := by
      rw [Real.dist_eq, sub_zero]
      exact (abs_lt_of_mem_uIoo hξ).trans hsε
    have hsε' : dist s 0 < ε := by rwa [Real.dist_eq, sub_zero]
    have hmin_s : h 0 ≤ h s := (hball hsε').2
    have hξpos := (hball hξε).1
    have h6 : ((2 + 1).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h6] at hT
    have hprod2 : (iteratedDeriv 3 h ξ * iteratedDeriv 3 h 0) *
        (iteratedDeriv 3 h 0 * s ^ 3) < 0 := mul_neg_of_pos_of_neg hξpos hprod
    have hneg : iteratedDeriv 3 h ξ * s ^ 3 < 0 := by
      by_contra hnn
      have hnn' : 0 ≤ iteratedDeriv 3 h ξ * s ^ 3 := le_of_not_gt hnn
      have : (iteratedDeriv 3 h ξ * iteratedDeriv 3 h 0) * (iteratedDeriv 3 h 0 * s ^ 3) =
          (iteratedDeriv 3 h ξ * s ^ 3) * (iteratedDeriv 3 h 0 * iteratedDeriv 3 h 0) := by ring
      have hnn2 := mul_nonneg hnn' (mul_self_nonneg (iteratedDeriv 3 h 0))
      linarith
    have : h s - h 0 < 0 := by
      rw [hT]
      exact div_neg_of_neg_of_pos hneg (by norm_num)
    linarith
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine key (ε / 2) (by positivity) ?_ ?_
    · rw [abs_of_pos (by positivity)]
      linarith
    · exact mul_neg_of_neg_of_pos hneg (by positivity)
  · refine key (-(ε / 2)) (by simp [hε.ne']) ?_ ?_
    · rw [abs_neg, abs_of_pos (by positivity)]
      linarith
    · have : 0 < (ε / 2) ^ 3 := by positivity
      have hs3 : (-(ε / 2)) ^ 3 = -((ε / 2) ^ 3) := by ring
      rw [hs3, mul_neg]
      exact neg_neg_of_pos (mul_pos hpos this)

/-- **Quartic upper bound in a null direction** (section `#flat`, displayed estimate in figure
`#fourth`). Let `h` be `C⁴` with a local minimum at `0` and `h''(0) = 0`, and suppose
`h⁗ ≤ 24 C` on `[-δ, δ]`. Then `h(s) - h(0) ≤ C s⁴` for every `s ∈ [-δ, δ]`.

The local minimum gives `h'(0) = 0` and, with `h''(0) = 0`, also `h'''(0) = 0`
(`iteratedDeriv_three_eq_zero`). Taylor's formula to order three then reads
`h(s) - h(0) = h⁗(ξ) s⁴ / 24` with `ξ` between `0` and `s`, hence in `[-δ, δ]`. The lower bound
`0 ≤ h(s) - h(0)` holds on the page because `f` minimizes energy; it is not part of this
statement. -/
theorem sub_le_mul_pow_four (h : ℝ → ℝ) {C δ : ℝ} (hh : ContDiff ℝ 4 h) (hmin : IsLocalMin h 0)
    (h2 : iteratedDeriv 2 h 0 = 0) (h4 : ∀ s ∈ Set.Icc (-δ) δ, iteratedDeriv 4 h s ≤ 24 * C) :
    ∀ s ∈ Set.Icc (-δ) δ, h s - h 0 ≤ C * s ^ 4 := by
  intro s hs
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  have h3 : iteratedDeriv 3 h 0 = 0 :=
    iteratedDeriv_three_eq_zero h (hh.of_le (by norm_num)) hmin h2
  have hz : ∀ k, 1 ≤ k → k ≤ 3 → iteratedDeriv k h 0 = 0 := by
    intro k hk1 hk2
    interval_cases k
    · rw [iteratedDeriv_one]
      exact hmin.deriv_eq_zero
    · exact h2
    · exact h3
  have hh4 : ContDiff ℝ (3 + 1 : ℕ) h := by exact_mod_cast hh
  obtain ⟨ξ, hξ, hT⟩ := sub_eq_taylor_remainder_of_flat h 3 hh4 hz hs0
  have hξδ : ξ ∈ Set.Icc (-δ) δ := by
    have hsδ : |s| ≤ δ := abs_le.mpr hs
    exact abs_le.mp ((abs_lt_of_mem_uIoo hξ).le.trans hsδ)
  have h24 : ((3 + 1).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hT, h24, div_le_iff₀ (by norm_num)]
  have hb := mul_le_mul_of_nonneg_right (h4 ξ hξδ) (by positivity : (0 : ℝ) ≤ s ^ 4)
  have he : iteratedDeriv (3 + 1) h ξ * s ^ (3 + 1) = iteratedDeriv 4 h ξ * s ^ 4 := rfl
  rw [he]
  linarith

/-! ### The pairing with the trial direction -/

/-- **Pairing arithmetic for the trial map** (section `#test`). Take `a ≥ 0`, the parameter
`s = -4a`, a pairing `w = ⟨X, W⟩ ≥ 3/4`, and two further terms `p₁` (the pairing with `-z`) and
`p₃` (the pairing with the remainder `R`) of absolute value at most `a`. Then `s w ≤ -3a` and
`p₁ + s w + p₃ ≤ a - 3a + a = -a`. -/
theorem pairing_le_neg {a s w p₁ p₃ : ℝ} (ha : 0 ≤ a) (hs : s = -4 * a) (hw : 3 / 4 ≤ w)
    (hp₁ : |p₁| ≤ a) (hp₃ : |p₃| ≤ a) : s * w ≤ -3 * a ∧ p₁ + s * w + p₃ ≤ -a := by
  subst hs
  have hsw : -4 * a * w ≤ -3 * a := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hw)]
  refine ⟨hsw, ?_⟩
  linarith [(abs_le.mp hp₁).2, (abs_le.mp hp₃).2]

/-! ### The limit that forces a null displacement direction -/

/-- **The second variation of the limiting direction vanishes** (section `#direction`). Let
`aₙ > 0` with `aₙ → 0`, `qₙ → q₀`, and suppose `Gₙ = ½ aₙ² qₙ + eₙ` with `|eₙ| ≤ K aₙ³` and
`0 ≤ Gₙ ≤ C aₙ⁴`. Then `q₀ = 0`.

Dividing by `aₙ²`: the upper bound gives `qₙ ≤ 2C aₙ² + 2K aₙ` and the lower bound
`0 ≤ Gₙ` gives `qₙ ≥ -2K aₙ`; both bounds tend to `0`. On the page `qₙ = Q_f(Z)` at the chosen
times, `Gₙ` is the energy excess, and the conclusion is `Q_f(Z_*) = 0`. No sign hypothesis on
`q₀` is needed. -/
theorem limit_eq_zero_of_quartic_bound (a q G e : ℕ → ℝ) {q₀ K C : ℝ} (ha : ∀ n, 0 < a n)
    (ha0 : Tendsto a atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 q₀))
    (hG : ∀ n, G n = 1 / 2 * a n ^ 2 * q n + e n) (he : ∀ n, |e n| ≤ K * a n ^ 3)
    (hG0 : ∀ n, 0 ≤ G n) (hGC : ∀ n, G n ≤ C * a n ^ 4) : q₀ = 0 := by
  have hsq : ∀ n, a n ^ 2 * q n = 2 * G n - 2 * e n := fun n => by rw [hG n]; ring
  have hlo : ∀ n, -2 * K * a n ≤ q n := fun n => by
    have h2 : 0 < a n ^ 2 := pow_pos (ha n) 2
    have hle : a n ^ 2 * (-2 * K * a n) ≤ a n ^ 2 * q n := by
      have := (abs_le.mp (he n)).2
      have h3 : a n ^ 2 * (-2 * K * a n) = -2 * (K * a n ^ 3) := by ring
      rw [h3, hsq n]
      linarith [hG0 n]
    exact le_of_mul_le_mul_left hle h2
  have hhi : ∀ n, q n ≤ 2 * C * a n ^ 2 + 2 * K * a n := fun n => by
    have h2 : 0 < a n ^ 2 := pow_pos (ha n) 2
    have hle : a n ^ 2 * q n ≤ a n ^ 2 * (2 * C * a n ^ 2 + 2 * K * a n) := by
      have := (abs_le.mp (he n)).1
      have h3 : a n ^ 2 * (2 * C * a n ^ 2 + 2 * K * a n) =
          2 * (C * a n ^ 4) + 2 * (K * a n ^ 3) := by ring
      rw [h3, hsq n]
      linarith [hGC n]
    exact le_of_mul_le_mul_left hle h2
  have hlo0 : Tendsto (fun n => -2 * K * a n) atTop (𝓝 0) := by
    simpa using ha0.const_mul (-2 * K)
  have hhi0 : Tendsto (fun n => 2 * C * a n ^ 2 + 2 * K * a n) atTop (𝓝 0) := by
    simpa using ((ha0.pow 2).const_mul (2 * C)).add (ha0.const_mul (2 * K))
  have hq0 : Tendsto q atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlo0 hhi0 hlo hhi
  exact tendsto_nhds_unique hq hq0

end RicciFlow.Analysis.SlowDecayScalarSteps
