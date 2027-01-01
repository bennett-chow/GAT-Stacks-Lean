/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The dyadic length criterion

Source: DG Stacks, harmonic maps, `harmonic-maps/criterion.html#theorem` and `#scales`
(used in `length.html`).

Let `S, G : [1, ∞) → [0, ∞)`. Think of `S(t)` as the speed of a curve at scale `t` and of
`G(t)` as the energy remaining beyond scale `t`. Assume

* `S` is nonincreasing,
* `G(t) → 0` as `t → ∞`,
* the energy identity `G(a) - G(b) = ∫_a^b S(t)^2 dt` holds for `1 ≤ a ≤ b`.

**Theorem** (`dyadic_length_criterion`). The length `∫_1^∞ S` is finite if and only if
`∫_1^∞ √(G(t)/t) dt` is finite.

Both functions are nonincreasing on `[1, ∞)`, so each integral is finite exactly when its dyadic
series is finite (`integrableOn_Ici_one_iff_summable_dyadic`). On the block `[2^k, 2^{k+1}]`, the
energy drop satisfies `2^k S(2^{k+1})^2 ≤ G(2^k) - G(2^{k+1}) ≤ 2^k S(2^k)^2`
(`dyadic_energy_bounds`). Write `s_k = S(2^k)`, `g_k = G(2^k)` and `a_k = 2^k s_k`.

* (⇐) `(2^k s_{k+1})^2 ≤ 2^k (g_k - g_{k+1}) ≤ 2^k g_k`, so `2^{k+1} s_{k+1} ≤ 2 √(2^k g_k)`.
* (⇒) Telescoping and `g → 0` give `2^n g_n ≤ Σ_{m ≥ 0} (2^{-m/2} a_{m+n})^2`. Hence
  `√(2^n g_n) ≤ Σ_m 2^{-m/2} a_{m+n}`, and this geometric average of the tail of `a` is summable
  in `n` (`summable_dyadic_forward`).

Finally `2^k √(g_k / 2^k) = √(2^k g_k)` matches the two dyadic series.
No continuity of `S` is assumed.
-/

namespace RicciFlow.Analysis.DyadicLength

open MeasureTheory Set Filter Topology

/-- **Block bounds.** If `f` is nonincreasing on `[1, ∞)`, then on the dyadic block
`[2^k, 2^{k+1}]`, which has length `2^k`, `f` is interval integrable and its integral lies between
`2^k f(2^{k+1})` and `2^k f(2^k)`. Monotonicity is the only hypothesis used. -/
theorem dyadic_integral_bounds (f : ℝ → ℝ) (hf : AntitoneOn f (Ici 1)) (k : ℕ) :
    IntervalIntegrable f volume ((2 : ℝ) ^ k) (2 ^ (k + 1)) ∧
    (2 : ℝ) ^ k * f (2 ^ (k + 1)) ≤ ∫ t in (2 : ℝ) ^ k..2 ^ (k + 1), f t ∧
      ∫ t in (2 : ℝ) ^ k..2 ^ (k + 1), f t ≤ (2 : ℝ) ^ k * f (2 ^ k) := by
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hab : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
  have hlen : (2 : ℝ) ^ (k + 1) - 2 ^ k = 2 ^ k := by ring
  have hsub : uIcc ((2 : ℝ) ^ k) (2 ^ (k + 1)) ⊆ Ici 1 := by
    rw [uIcc_of_le hab]; exact fun t ht => le_trans h1 ht.1
  have hint : IntervalIntegrable f volume ((2 : ℝ) ^ k) (2 ^ (k + 1)) :=
    (hf.mono hsub).intervalIntegrable
  refine ⟨hint, ?_, ?_⟩
  · have := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint
      (fun t ht => hf (le_trans h1 ht.1) (le_trans h1 hab) ht.2)
    simpa [intervalIntegral.integral_const, hlen] using this
  · have := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const
      (fun t ht => hf h1 (le_trans h1 ht.1) ht.1)
    simpa [intervalIntegral.integral_const, hlen] using this

/-- The dyadic block integrals of a nonincreasing `f` add up to `∫_1^{2^N} f`. -/
theorem integral_one_two_pow (f : ℝ → ℝ) (hf : AntitoneOn f (Ici 1)) (N : ℕ) :
    ∑ k ∈ Finset.range N, ∫ t in (2 : ℝ) ^ k..2 ^ (k + 1), f t = ∫ t in (1 : ℝ)..2 ^ N, f t := by
  have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := fun k : ℕ => (2 : ℝ) ^ k) (n := N) (fun k _ => (dyadic_integral_bounds f hf k).1)
  simpa using this

/-- **Dyadic integral test.** Let `f ≥ 0` be nonincreasing on `[1, ∞)`. Then `f` is integrable
on `[1, ∞)` if and only if `Σ_k 2^k f(2^k) < ∞`. The block bounds give
`Σ_{k<N} 2^k f(2^{k+1}) ≤ ∫_1^{2^N} f ≤ Σ_{k<N} 2^k f(2^k)`. Nonnegativity of `f` makes the norm
equal to `f` and the partial sums monotone. -/
theorem integrableOn_Ici_one_iff_summable_dyadic (f : ℝ → ℝ) (h0 : ∀ t ∈ Ici (1 : ℝ), 0 ≤ f t)
    (hf : AntitoneOn f (Ici 1)) :
    IntegrableOn f (Ici 1) ↔ Summable (fun k : ℕ => (2 : ℝ) ^ k * f (2 ^ k)) := by
  have hpow : ∀ N : ℕ, (1 : ℝ) ≤ 2 ^ N := fun N => one_le_pow₀ (by norm_num)
  have hfi : ∀ N : ℕ, IntegrableOn f (Ioc 1 (2 ^ N)) := by
    intro N
    have hsub : uIcc (1 : ℝ) (2 ^ N) ⊆ Ici 1 := by
      rw [uIcc_of_le (hpow N)]; exact fun t ht => ht.1
    exact ((hf.mono hsub).intervalIntegrable (μ := volume)).1
  constructor
  · intro hI
    have hb : ∀ N, ∑ k ∈ Finset.range N, (2 : ℝ) ^ k * f (2 ^ (k + 1)) ≤ ∫ t in Ici 1, f t := by
      intro N
      calc ∑ k ∈ Finset.range N, (2 : ℝ) ^ k * f (2 ^ (k + 1))
          ≤ ∑ k ∈ Finset.range N, ∫ t in (2 : ℝ) ^ k..2 ^ (k + 1), f t :=
            Finset.sum_le_sum fun k _ => (dyadic_integral_bounds f hf k).2.1
        _ = ∫ t in Ioc 1 (2 ^ N), f t := by
            rw [integral_one_two_pow f hf N, intervalIntegral.integral_of_le (hpow N)]
        _ ≤ ∫ t in Ici 1, f t :=
            setIntegral_mono_set hI ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ h0))
              (ae_of_all _ fun t (ht : t ∈ Ioc 1 (2 ^ N)) => le_of_lt ht.1)
    have hs : Summable (fun k : ℕ => (2 : ℝ) ^ k * f (2 ^ (k + 1))) :=
      summable_of_sum_range_le (fun k => mul_nonneg (by positivity) (h0 _ (hpow _))) hb
    have hs2 : Summable (fun k : ℕ => (2 : ℝ) ^ (k + 1) * f (2 ^ (k + 1))) := by
      refine (hs.mul_left 2).congr fun k => ?_
      rw [pow_succ]; ring
    exact (summable_nat_add_iff 1).mp hs2
  · intro hs
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (∑' k, (2 : ℝ) ^ k * f (2 ^ k)) 1
      hfi (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
      (Eventually.of_forall fun N => ?_)
    have hcongr : ∫ x in (1 : ℝ)..2 ^ N, ‖f x‖ = ∫ x in (1 : ℝ)..2 ^ N, f x := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (hpow N)] at ht
      exact Real.norm_of_nonneg (h0 t ht.1)
    rw [hcongr, ← integral_one_two_pow f hf N]
    calc ∑ k ∈ Finset.range N, ∫ t in (2 : ℝ) ^ k..2 ^ (k + 1), f t
        ≤ ∑ k ∈ Finset.range N, (2 : ℝ) ^ k * f (2 ^ k) :=
          Finset.sum_le_sum fun k _ => (dyadic_integral_bounds f hf k).2.2
      _ ≤ ∑' k, (2 : ℝ) ^ k * f (2 ^ k) :=
          hs.sum_le_tsum _ fun k _ => mul_nonneg (by positivity) (h0 _ (hpow _))

/-- The energy identity `G(a) - G(b) = ∫_a^b S^2` makes `G` nonincreasing on `[1, ∞)`,
since the integrand `S^2` is nonnegative. -/
theorem antitoneOn_of_energy (S G : ℝ → ℝ)
    (hGS : ∀ a b : ℝ, 1 ≤ a → a ≤ b → G a - G b = ∫ t in a..b, S t ^ 2) :
    AntitoneOn G (Ici 1) := by
  intro a ha b hb hab
  have h := hGS a b ha hab
  have : 0 ≤ ∫ t in a..b, S t ^ 2 := intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
  linarith

/-- **Dyadic energy bounds.** Under the energy identity, with `S ≥ 0` nonincreasing on `[1, ∞)`,
the energy lost on `[2^k, 2^{k+1}]` satisfies
`2^k S(2^{k+1})^2 ≤ G(2^k) - G(2^{k+1}) ≤ 2^k S(2^k)^2`.
Nonnegativity of `S` makes `S^2` nonincreasing. -/
theorem dyadic_energy_bounds (S G : ℝ → ℝ) (hS0 : ∀ t ∈ Ici (1 : ℝ), 0 ≤ S t)
    (hS : AntitoneOn S (Ici 1))
    (hGS : ∀ a b : ℝ, 1 ≤ a → a ≤ b → G a - G b = ∫ t in a..b, S t ^ 2) (k : ℕ) :
    (2 : ℝ) ^ k * S (2 ^ (k + 1)) ^ 2 ≤ G (2 ^ k) - G (2 ^ (k + 1)) ∧
      G (2 ^ k) - G (2 ^ (k + 1)) ≤ (2 : ℝ) ^ k * S (2 ^ k) ^ 2 := by
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hab : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
  have hlen : (2 : ℝ) ^ (k + 1) - 2 ^ k = 2 ^ k := by ring
  have hS2 : AntitoneOn (fun t => S t ^ 2) (Ici 1) := fun x hx y hy hxy =>
    pow_le_pow_left₀ (hS0 y hy) (hS hx hy hxy) 2
  have hsub : uIcc ((2 : ℝ) ^ k) (2 ^ (k + 1)) ⊆ Ici 1 := by
    rw [uIcc_of_le hab]; exact fun t ht => le_trans h1 ht.1
  have hint : IntervalIntegrable (fun t => S t ^ 2) volume ((2 : ℝ) ^ k) (2 ^ (k + 1)) :=
    (hS2.mono hsub).intervalIntegrable
  rw [hGS _ _ h1 hab]
  constructor
  · have := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint
      (fun t ht => hS2 (le_trans h1 ht.1) (le_trans h1 hab) ht.2)
    simpa [intervalIntegral.integral_const, hlen] using this
  · have := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const
      (fun t ht => hS2 h1 (le_trans h1 ht.1) ht.1)
    simpa [intervalIntegral.integral_const, hlen] using this

/-- **Forward step for sequences.** Let `s_k ≥ 0` and `g_k → 0`. Assume the energy drops satisfy
`g_k - g_{k+1} ≤ 2^k s_k^2`, and that `a_k = 2^k s_k` is summable. Then `Σ_k √(2^k g_k) < ∞`.
With `q = 1/√2` and `x_{n,m} = q^m a_{m+n}`, telescoping gives
`2^n (g_n - g_{N+n}) ≤ Σ_{m<N} x_{n,m}^2 ≤ (Σ_m x_{n,m})^2`. Letting `N → ∞` (here `g → 0`
is used) gives `√(2^n g_n) ≤ B_n := Σ_m x_{n,m}`. Exchanging the finite sum over `n < N` with the
series over `m` gives `Σ_{n<N} B_n ≤ (1 - q)⁻¹ Σ_k a_k`. -/
theorem summable_dyadic_forward (s g : ℕ → ℝ) (hs : ∀ k, 0 ≤ s k)
    (hg : Tendsto g atTop (𝓝 0))
    (hhi : ∀ k, g k - g (k + 1) ≤ (2 : ℝ) ^ k * s k ^ 2)
    (ha : Summable (fun k => (2 : ℝ) ^ k * s k)) :
    Summable (fun k => Real.sqrt ((2 : ℝ) ^ k * g k)) := by
  set a : ℕ → ℝ := fun k => (2 : ℝ) ^ k * s k with ha_def
  have ha0 : ∀ k, 0 ≤ a k := fun k => mul_nonneg (by positivity) (hs k)
  set q : ℝ := (Real.sqrt 2)⁻¹ with hq_def
  have hq0 : 0 ≤ q := by positivity
  have hq2 : q ^ 2 = 2⁻¹ := by
    rw [hq_def, inv_pow, Real.sq_sqrt (by norm_num)]
  have hq1 : q < 1 := by nlinarith
  set x : ℕ → ℕ → ℝ := fun n m => q ^ m * a (m + n) with hx_def
  have hx0 : ∀ n m, 0 ≤ x n m := fun n m => mul_nonneg (pow_nonneg hq0 _) (ha0 _)
  have hxs : ∀ n, Summable (x n) := fun n =>
    Summable.of_nonneg_of_le (hx0 n)
      (fun m => mul_le_of_le_one_left (ha0 _) (pow_le_one₀ hq0 hq1.le))
      ((summable_nat_add_iff n).mpr ha)
  set B : ℕ → ℝ := fun n => ∑' m, x n m with hB_def
  have hB0 : ∀ n, 0 ≤ B n := fun n => tsum_nonneg (hx0 n)
  -- the decisive identity: `2^n * (2^(m+n) s_{m+n}^2) = (x n m)^2`
  have hid : ∀ n m, (2 : ℝ) ^ n * ((2 : ℝ) ^ (m + n) * s (m + n) ^ 2) = x n m ^ 2 := by
    intro n m
    have e1 : x n m ^ 2 = (q ^ 2) ^ m * 2 ^ m * (2 ^ m * 2 ^ n * 2 ^ n * s (m + n) ^ 2) := by
      simp only [hx_def, ha_def]; ring
    have e2 : ((2 : ℝ)⁻¹) ^ m * 2 ^ m = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
    rw [e1, hq2, e2, one_mul]; ring
  -- finite telescoping bound for `2^n g_n`
  have hfin : ∀ n N, (2 : ℝ) ^ n * g n ≤ B n ^ 2 + (2 : ℝ) ^ n * g (N + n) := by
    intro n N
    have htel : g n - g (N + n) = ∑ m ∈ Finset.range N, (g (m + n) - g (m + 1 + n)) := by
      rw [Finset.sum_range_sub' (fun m => g (m + n))]; simp
    have h1 : (2 : ℝ) ^ n * (g n - g (N + n)) ≤ ∑ m ∈ Finset.range N, x n m ^ 2 := by
      rw [htel, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [← hid]
      have := hhi (m + n)
      rw [show m + 1 + n = m + n + 1 by ring]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h2 : ∑ m ∈ Finset.range N, x n m ^ 2 ≤ (∑ m ∈ Finset.range N, x n m) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun m _ => hx0 n m)
    have h3 : ∑ m ∈ Finset.range N, x n m ≤ B n :=
      (hxs n).sum_le_tsum _ (fun m _ => hx0 n m)
    have h4 : (∑ m ∈ Finset.range N, x n m) ^ 2 ≤ B n ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun m _ => hx0 n m) h3 2
    nlinarith
  have hsq : ∀ n, Real.sqrt ((2 : ℝ) ^ n * g n) ≤ B n := by
    intro n
    have hlim : Tendsto (fun N => B n ^ 2 + (2 : ℝ) ^ n * g (N + n)) atTop
        (𝓝 (B n ^ 2 + (2 : ℝ) ^ n * 0)) :=
      tendsto_const_nhds.add ((hg.comp (tendsto_add_atTop_nat n)).const_mul _)
    have := ge_of_tendsto' hlim (hfin n)
    rw [mul_zero, add_zero] at this
    calc Real.sqrt ((2 : ℝ) ^ n * g n) ≤ Real.sqrt (B n ^ 2) := Real.sqrt_le_sqrt this
      _ = B n := Real.sqrt_sq (hB0 n)
  -- summability of `B` by exchanging a finite sum with the series
  have hBsum : Summable B := by
    refine summable_of_sum_range_le hB0 (c := (1 - q)⁻¹ * ∑' k, a k) fun N => ?_
    have hA : ∀ m, ∑ n ∈ Finset.range N, a (m + n) ≤ ∑' k, a k := by
      intro m
      have := Finset.sum_range_add a m N
      have h0 : 0 ≤ ∑ k ∈ Finset.range m, a k := Finset.sum_nonneg fun k _ => ha0 k
      have h1 : ∑ k ∈ Finset.range (m + N), a k ≤ ∑' k, a k :=
        ha.sum_le_tsum _ (fun k _ => ha0 k)
      linarith
    calc ∑ n ∈ Finset.range N, B n = ∑' m, ∑ n ∈ Finset.range N, x n m :=
          (Summable.tsum_finsetSum fun n _ => hxs n).symm
      _ ≤ ∑' m, q ^ m * ∑' k, a k := by
          refine Summable.tsum_le_tsum (fun m => ?_) (summable_sum fun n _ => hxs n)
            ((summable_geometric_of_lt_one hq0 hq1).mul_right _)
          simp only [hx_def, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hA m) (pow_nonneg hq0 _)
      _ = (1 - q)⁻¹ * ∑' k, a k := by rw [tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1]
  exact Summable.of_nonneg_of_le (fun n => Real.sqrt_nonneg _) hsq hBsum

/-- **Dyadic criterion for sequences.** Let `s_k, g_k ≥ 0` with `g_k → 0`, and assume the
two-sided energy bounds `2^k s_{k+1}^2 ≤ g_k - g_{k+1} ≤ 2^k s_k^2`. Then
`Σ 2^k s_k < ∞` if and only if `Σ √(2^k g_k) < ∞`. The lower bound and `g_{k+1} ≥ 0` give (⇐).
The upper bound and `g → 0` give (⇒). -/
theorem summable_dyadic_iff (s g : ℕ → ℝ) (hs : ∀ k, 0 ≤ s k) (hg0 : ∀ k, 0 ≤ g k)
    (hg : Tendsto g atTop (𝓝 0))
    (hlo : ∀ k, (2 : ℝ) ^ k * s (k + 1) ^ 2 ≤ g k - g (k + 1))
    (hhi : ∀ k, g k - g (k + 1) ≤ (2 : ℝ) ^ k * s k ^ 2) :
    Summable (fun k => (2 : ℝ) ^ k * s k) ↔ Summable (fun k => Real.sqrt ((2 : ℝ) ^ k * g k)) := by
  constructor
  · exact summable_dyadic_forward s g hs hg hhi
  · intro hsum
    have hb : ∀ k, (2 : ℝ) ^ (k + 1) * s (k + 1) ≤ 2 * Real.sqrt ((2 : ℝ) ^ k * g k) := by
      intro k
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      have hx : 0 ≤ (2 : ℝ) ^ k * s (k + 1) := mul_nonneg h2.le (hs _)
      have hsq : ((2 : ℝ) ^ k * s (k + 1)) ^ 2 ≤ (2 : ℝ) ^ k * g k := by
        have := hlo k
        have := hg0 (k + 1)
        have e : ((2 : ℝ) ^ k * s (k + 1)) ^ 2 = 2 ^ k * (2 ^ k * s (k + 1) ^ 2) := by ring
        rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) h2.le
      have := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq hx] at this
      rw [pow_succ]; nlinarith
    have : Summable (fun k => (2 : ℝ) ^ (k + 1) * s (k + 1)) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (hs _)) hb (hsum.mul_left 2)
    exact (summable_nat_add_iff 1).mp this

/-- **Dyadic length criterion** (harmonic maps, `criterion.html#theorem`).
Let `S, G ≥ 0` on `[1, ∞)` with `S` nonincreasing and `G(t) → 0`. Assume the energy identity
`G(a) - G(b) = ∫_a^b S^2` for `1 ≤ a ≤ b`. Then `S` is integrable on `[1, ∞)` (finite length)
if and only if `t ↦ √(G(t)/t)` is integrable on `[1, ∞)`.
`G ≥ 0` makes `√(G/t)` nonincreasing. Together with the monotonicity of `S`, this reduces both
sides to dyadic series. -/
theorem dyadic_length_criterion (S G : ℝ → ℝ) (hS0 : ∀ t ∈ Set.Ici (1 : ℝ), 0 ≤ S t)
    (hG0 : ∀ t ∈ Set.Ici (1 : ℝ), 0 ≤ G t) (hS : AntitoneOn S (Set.Ici 1))
    (hG : Filter.Tendsto G Filter.atTop (nhds 0))
    (hGS : ∀ a b : ℝ, 1 ≤ a → a ≤ b → G a - G b = ∫ t in a..b, S t ^ 2) :
    MeasureTheory.IntegrableOn S (Set.Ici 1) ↔
      MeasureTheory.IntegrableOn (fun t => Real.sqrt (G t / t)) (Set.Ici 1) := by
  have hGa := antitoneOn_of_energy S G hGS
  have hpos : ∀ k : ℕ, (1 : ℝ) ≤ 2 ^ k := fun k => one_le_pow₀ (by norm_num)
  have hW0 : ∀ t ∈ Ici (1 : ℝ), 0 ≤ Real.sqrt (G t / t) := fun t _ => Real.sqrt_nonneg _
  have hW : AntitoneOn (fun t => Real.sqrt (G t / t)) (Ici 1) := by
    intro a ha b hb hab
    have ha' : (0 : ℝ) < a := lt_of_lt_of_le one_pos ha
    apply Real.sqrt_le_sqrt
    calc G b / b ≤ G a / b :=
          div_le_div_of_nonneg_right (hGa ha hb hab) (by linarith [mem_Ici.mp hb])
      _ ≤ G a / a := div_le_div_of_nonneg_left (hG0 a ha) ha' hab
  rw [integrableOn_Ici_one_iff_summable_dyadic S hS0 hS,
    integrableOn_Ici_one_iff_summable_dyadic _ hW0 hW]
  have key := summable_dyadic_iff (fun k => S (2 ^ k)) (fun k => G (2 ^ k))
    (fun k => hS0 _ (hpos k)) (fun k => hG0 _ (hpos k))
    (hG.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
    (fun k => by simpa using (dyadic_energy_bounds S G hS0 hS hGS k).1)
    (fun k => by simpa using (dyadic_energy_bounds S G hS0 hS hGS k).2)
  rw [key]
  congr! 2 with k
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [Real.sqrt_div' _ h2.le]
  rw [Real.sqrt_mul h2.le]
  field_simp
  rw [Real.sq_sqrt h2.le]

end RicciFlow.Analysis.DyadicLength
