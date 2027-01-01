/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Order.Floor

/-! # Tent graphs: height, length and area

Source: Geometric Measure Theory, Chapter 6 §9, "Images under Lipschitz maps",
page `/geometric-measure-theory/lipschitz.html`, the #teeth section, its #tent-graph figure
and the #numbers fold-out inside that section.

For a natural number `N ≥ 1` the *tent function* is
`h_N(x) = dist(x, N⁻¹ℤ) = |N x - round (N x)| / N`. Its graph over `[0, 1]` consists of
`N` tents of slopes `+1` and `-1`, each of base `1/N` and height `1/(2N)`.
In Lean this is `tent N x`; for `N = 0` Lean's convention `a / 0 = 0` makes `tent 0 = 0`,
and every statement that needs `N ≥ 1` assumes it.

What is proved here.
* `isLeast_tent`: for `N ≥ 1`, `tent N x` is the least value of `|x - k / N|` over `k : ℤ`,
  so it is the distance from `x` to `N⁻¹ℤ`; the least value is attained at `k = round (N x)`.
* `tent_nonneg`, `tent_le`: `0 ≤ tent N x ≤ 1 / (2N)` for every `x`;
  `tent_half`: the value `1 / (2N)` is attained at `x = 1 / (2N)` when `N ≥ 1`.
* `tendstoUniformly_tent`: `tent N → 0` uniformly on `ℝ` as `N → ∞`.
* `integral_abs_sub_round`: `∫₀¹ |y - round y| dy = 1/4`, and
  `integral_tent`: the area under the graph is `∫₀¹ h_N = 1 / (4N)` for `N ≥ 1`.
  The page computes the same area as `N · ½ · (1/N) · (1/(2N))`.
* `hasDerivAt_tent_rise`, `hasDerivAt_tent_fall`: on the open left half `(k/N, (2k+1)/(2N))`
  of each cell the derivative is `+1`, and on the open right half `((2k+1)/(2N), (k+1)/N)` it
  is `-1`.
* `integral_sqrt_one_add_deriv_sq_tent`: the arc-length integral
  `∫₀¹ √(1 + h_N'(x)²) dx` equals `√2` for every `N ≥ 1`. Here `deriv` is Mathlib's derivative,
  which takes the junk value `0` at the corners `m / (2N)`; these countably many points have
  measure zero and do not affect the integral. That this integral is the length of the graph
  (the definition of length for a Lipschitz curve) is not proved here.
* `abs_integral_region_le`: if `|g| ≤ K` on the region `{0 ≤ x ≤ 1, 0 ≤ y ≤ h_N(x)}`, then the
  iterated integral of `g` over the region `{0 < x < 1, 0 < y < h_N(x)}` has absolute value at
  most `K / (4N)`. No measurability of `g` is assumed (a non-integrable function has integral
  `0` in Mathlib, which satisfies the bound).

How this is used on the page (not proved here). For a one-form `α = P dx + Q dy`, Stokes'
formula on each triangle gives `∫_{F_N} α - ∫_F α = -∫_{0<y<h_N(x), 0<x<1} dα`, where
`F_N(x) = (x, h_N(x))` and `F(x) = (x, 0)`. Applying `abs_integral_region_le` to the coefficient
`g = ∂ₓQ - ∂ᵧP` of `dα` with `K = ‖dα‖_∞` gives the page's bound `‖dα‖_∞ / (4N)`. Stokes' formula
and the passage to currents are not formalized here. The page's sign check with `α = y dx`
uses `∫_{F_N} y dx = ∫₀¹ h_N = 1/(4N)`, which is `integral_tent`.
-/

namespace RicciFlow.MeasureTheory.TentGraphArea

open _root_.MeasureTheory Filter Set

/-- The tent function `h_N(x) = |N x - round (N x)| / N`, the distance from `x` to the lattice
`N⁻¹ℤ` when `N ≥ 1` (see `isLeast_tent`). Lean's `a / 0 = 0` gives `tent 0 = 0`. -/
noncomputable def tent (N : ℕ) (x : ℝ) : ℝ := |(N : ℝ) * x - round ((N : ℝ) * x)| / N

/-- The distance to the nearest integer, `y ↦ |y - round y|`, is continuous. It equals
`min (fract y) (1 - fract y)`, and `t ↦ min t (1 - t)` takes the same value `0` at `0` and `1`. -/
theorem continuous_abs_sub_round : Continuous fun y : ℝ => |y - round y| := by
  have h : Continuous ((fun t : ℝ => min t (1 - t)) ∘ Int.fract) :=
    ContinuousOn.comp_fract''
      (continuous_id.min (continuous_const.sub continuous_id)).continuousOn (by norm_num)
  refine h.congr fun y => ?_
  simp only [Function.comp_apply, abs_sub_round_eq_min]

/-- The distance to the nearest integer has period `1`, since `round (y + 1) = round y + 1`. -/
theorem periodic_abs_sub_round : Function.Periodic (fun y : ℝ => |y - round y|) 1 := by
  intro y
  simp only [round_add_one, Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub]

/-- Each tent function is continuous on `ℝ`. -/
theorem continuous_tent (N : ℕ) : Continuous (tent N) :=
  (continuous_abs_sub_round.comp (continuous_const.mul continuous_id :
    Continuous fun x : ℝ => (N : ℝ) * x)).div_const (N : ℝ)

/-- **Distance to the lattice.** For `N ≥ 1`, `tent N x` is the least of the numbers
`|x - k / N|` with `k : ℤ`. The least value is attained at `k = round (N x)`, and the lower
bound is Mathlib's `round_le` applied to `N x`, divided by `N > 0`. -/
theorem isLeast_tent (N : ℕ) (hN : 1 ≤ N) (x : ℝ) :
    IsLeast (Set.range fun k : ℤ => |x - k / N|) (tent N x) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have key : ∀ k : ℤ, |x - k / N| = |(N : ℝ) * x - k| / N := by
    intro k
    have : x - k / N = ((N : ℝ) * x - k) / N := by field_simp
    rw [this, abs_div, abs_of_pos hN']
  constructor
  · refine ⟨round ((N : ℝ) * x), ?_⟩
    change |x - (round ((N : ℝ) * x) : ℝ) / N| = tent N x
    rw [key]
    rfl
  · rintro _ ⟨k, rfl⟩
    change tent N x ≤ |x - k / N|
    rw [key]
    unfold tent
    gcongr ?_ / _
    exact round_le _ _

/-- The tent function is nonnegative. -/
theorem tent_nonneg (N : ℕ) (x : ℝ) : 0 ≤ tent N x :=
  div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

/-- **Height bound.** `tent N x ≤ 1 / (2N)`, from `|y - round y| ≤ 1/2` (`abs_sub_round`). For
`N = 0` both sides are `0` by Lean's convention `a / 0 = 0`. -/
theorem tent_le (N : ℕ) (x : ℝ) : tent N x ≤ 1 / (2 * N) := by
  unfold tent
  calc |(N : ℝ) * x - round ((N : ℝ) * x)| / N ≤ (1 / 2) / (N : ℝ) := by
        gcongr
        exact abs_sub_round _
    _ = 1 / (2 * N) := by rw [div_div]

/-- **The height is attained.** For `N ≥ 1`, the tent function equals `1 / (2N)` at the midpoint
`x = 1 / (2N)` of the first cell: there `N x = 1/2` and `round (1/2) = 1`. -/
theorem tent_half (N : ℕ) (hN : 1 ≤ N) : tent N (1 / (2 * N)) = 1 / (2 * N) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (N : ℝ) * (1 / (2 * N)) = 1 / 2 := by field_simp
  have hr : round (1 / 2 : ℝ) = 1 := round_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  unfold tent
  rw [h1, hr, Int.cast_one, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, abs_neg,
    abs_of_pos (by norm_num), div_div]

/-- **Uniform convergence to zero.** `tent N → 0` uniformly on `ℝ`, because
`0 ≤ tent N x ≤ 1 / (2N)` (`tent_nonneg`, `tent_le`). -/
theorem tendstoUniformly_tent :
    TendstoUniformly (fun N : ℕ => tent N) (fun _ => 0) Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  filter_upwards [Filter.eventually_ge_atTop n] with N hN x
  have hpos : (0 : ℝ) < 1 / ε := by positivity
  have hNn : (n : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have h1 : 1 < (N : ℝ) * ε := by
    have := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hn hNn)
    linarith
  rw [dist_comm, Real.dist_eq, sub_zero, abs_of_nonneg (tent_nonneg N x)]
  calc tent N x ≤ 1 / (2 * N) := tent_le N x
    _ < ε := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith

/-- **Area of one tent profile.** `∫₀¹ |y - round y| dy = 1/4`: on `[0, 1/2]` the integrand is
`y`, on `[1/2, 1]` it is `1 - y`, and each piece has integral `1/8`. -/
theorem integral_abs_sub_round : ∫ y in (0 : ℝ)..1, |y - round y| = 1 / 4 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ => |y - round y|) volume a b :=
    fun a b => continuous_abs_sub_round.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 2)) (hi (1 / 2) 1)]
  have h1 : ∫ y in (0 : ℝ)..1 / 2, |y - round y| = ∫ y in (0 : ℝ)..1 / 2, y := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hy
    rw [abs_sub_round_eq_min, Int.fract_eq_self.mpr ⟨hy.1, by linarith [hy.2]⟩]
    exact min_eq_left (by linarith [hy.2])
  have h2 : ∫ y in (1 / 2 : ℝ)..1, |y - round y| = ∫ y in (1 / 2 : ℝ)..1, (1 - y) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hy
    have hr : round y = 1 :=
      round_eq_iff.mpr ⟨by push_cast; linarith [hy.1], by push_cast; linarith [hy.2]⟩
    rw [hr, Int.cast_one, abs_of_nonpos (by linarith [hy.2])]
    ring
  have h3 := intervalIntegral.integral_comp_sub_left (fun y : ℝ => y) (1 : ℝ) (a := 1 / 2)
    (b := 1)
  rw [h1, h2, h3, integral_id, integral_id]
  norm_num

/-- **Area under the tents.** For `N ≥ 1`, `∫₀¹ h_N(x) dx = 1 / (4N)`. The substitution
`y = N x` turns the integral into `(1/N²) ∫₀ᴺ |y - round y| dy`; periodicity
(`periodic_abs_sub_round`) gives `∫₀ᴺ = N · ∫₀¹ = N/4` (`integral_abs_sub_round`). -/
theorem integral_tent (N : ℕ) (hN : 1 ≤ N) : ∫ x in (0 : ℝ)..1, tent N x = 1 / (4 * N) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ => |y - round y|) volume a b :=
    fun a b => continuous_abs_sub_round.intervalIntegrable a b
  have h1 : (∫ x in (0 : ℝ)..1, tent N x) =
      (∫ x in (0 : ℝ)..1, |(N : ℝ) * x - round ((N : ℝ) * x)|) / N := by
    rw [← intervalIntegral.integral_div]
    rfl
  have h2 := intervalIntegral.integral_comp_mul_left (fun y : ℝ => |y - round y|) hN0
    (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at h2
  have h3 := periodic_abs_sub_round.intervalIntegral_add_zsmul_eq (N : ℤ) 0 hi
  simp only [zero_add, zsmul_eq_mul, mul_one, Int.cast_natCast, integral_abs_sub_round] at h3
  rw [h1, h2, h3, inv_mul_cancel_left₀ hN0, div_div]

/-- **Slope `+1` on rising halves.** For `N ≥ 1`, `k : ℤ` and `k/N < x < (2k+1)/(2N)`, the tent
function has derivative `1` at `x`: near `x` we have `round (N y) = k`, so
`tent N y = y - k/N`. -/
theorem hasDerivAt_tent_rise (N : ℕ) (hN : 1 ≤ N) (k : ℤ) (x : ℝ) (h₁ : k / N < x)
    (h₂ : x < (2 * k + 1) / (2 * N)) : HasDerivAt (tent N) 1 x := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := hN'.ne'
  have hev : tent N =ᶠ[nhds x] fun y => y - k / N := by
    filter_upwards [Ioo_mem_nhds h₁ h₂] with y hy
    have a1 := (div_lt_iff₀ hN').mp hy.1
    have a2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * N)).mp hy.2
    have hr : round ((N : ℝ) * y) = k := round_eq_iff.mpr ⟨by linarith, by linarith⟩
    unfold tent
    rw [hr, abs_of_pos (by linarith)]
    field_simp
  exact ((hasDerivAt_id' x).sub_const _).congr_of_eventuallyEq hev

/-- **Slope `-1` on falling halves.** For `N ≥ 1`, `k : ℤ` and `(2k+1)/(2N) < x < (k+1)/N`,
the tent function has derivative `-1` at `x`: near `x` we have `round (N y) = k + 1`, so
`tent N y = (k+1)/N - y`. -/
theorem hasDerivAt_tent_fall (N : ℕ) (hN : 1 ≤ N) (k : ℤ) (x : ℝ)
    (h₁ : (2 * k + 1) / (2 * N) < x) (h₂ : x < (k + 1) / N) : HasDerivAt (tent N) (-1) x := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := hN'.ne'
  have hev : tent N =ᶠ[nhds x] fun y => (k + 1) / N - y := by
    filter_upwards [Ioo_mem_nhds h₁ h₂] with y hy
    have a1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * N)).mp hy.1
    have a2 := (lt_div_iff₀ hN').mp hy.2
    have hr : round ((N : ℝ) * y) = k + 1 :=
      round_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    unfold tent
    rw [hr, abs_of_neg (by push_cast; linarith)]
    push_cast
    field_simp
    ring
  exact ((hasDerivAt_id' x).const_sub _).congr_of_eventuallyEq hev

/-- **Length integral.** For `N ≥ 1`, `∫₀¹ √(1 + h_N'(x)²) dx = √2`, where `h_N'` is Mathlib's
`deriv (tent N)`. Off the countable set `{m / (2N) : m ∈ ℤ}` of corners the point `x` lies in
an open rising or falling half-cell, so `h_N'(x) = ±1` (`hasDerivAt_tent_rise`,
`hasDerivAt_tent_fall`) and the integrand is `√2`; the corners have measure zero. -/
theorem integral_sqrt_one_add_deriv_sq_tent (N : ℕ) (hN : 1 ≤ N) :
    ∫ x in (0 : ℝ)..1, Real.sqrt (1 + deriv (tent N) x ^ 2) = Real.sqrt 2 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h2N : (0 : ℝ) < 2 * N := by positivity
  have hcount : (Set.range fun m : ℤ => (m : ℝ) / (2 * N)).Countable := Set.countable_range _
  have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 →
      Real.sqrt (1 + deriv (tent N) x ^ 2) = Real.sqrt 2 := by
    filter_upwards [hcount.ae_notMem volume] with x hx _
    have hne : ∀ m : ℤ, x ≠ m / (2 * N) := fun m h => hx ⟨m, h.symm⟩
    have hk1 : ((⌊(N : ℝ) * x⌋ : ℤ) : ℝ) ≤ N * x := Int.floor_le _
    have hk2 : (N : ℝ) * x < ⌊(N : ℝ) * x⌋ + 1 := Int.lt_floor_add_one _
    set k : ℤ := ⌊(N : ℝ) * x⌋ with hk
    have hx1 : (k : ℝ) < N * x := by
      refine lt_of_le_of_ne hk1 fun h => hne (2 * k) ?_
      rw [eq_div_iff h2N.ne']
      push_cast
      linarith
    have hsq : deriv (tent N) x ^ 2 = 1 := by
      rcases lt_trichotomy (2 * ((N : ℝ) * x)) (2 * k + 1) with h | h | h
      · rw [(hasDerivAt_tent_rise N hN k x ((div_lt_iff₀ hN').mpr (by linarith))
          ((lt_div_iff₀ h2N).mpr (by linarith))).deriv]
        norm_num
      · exact absurd (by rw [eq_div_iff h2N.ne']; push_cast; linarith) (hne (2 * k + 1))
      · rw [(hasDerivAt_tent_fall N hN k x ((div_lt_iff₀ h2N).mpr (by linarith))
          ((lt_div_iff₀ hN').mpr (by linarith))).deriv]
        norm_num
    rw [hsq]
    norm_num
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]
  simp

/-- **Integrals over the region under the tents.** For `N ≥ 1`, if `|g x y| ≤ K` whenever
`0 ≤ x ≤ 1` and `0 ≤ y ≤ h_N(x)`, then
`|∫₀¹ ∫₀^{h_N(x)} g x y dy dx| ≤ K / (4N)`. The inner integral is at most `K · h_N(x)` (the
bound on `g`), and `∫₀¹ K h_N = K / (4N)` (`integral_tent`). No measurability of `g` is
assumed. -/
theorem abs_integral_region_le (N : ℕ) (hN : 1 ≤ N) (g : ℝ → ℝ → ℝ) (K : ℝ)
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc 0 (tent N x), |g x y| ≤ K) :
    |∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..tent N x, g x y| ≤ K / (4 * N) := by
  have hin : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ‖∫ y in (0 : ℝ)..tent N x, g x y‖ ≤ K * tent N x := by
    intro x hx
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := tent N x) (C := K)
      (f := g x) (fun y hy => by
        rw [Set.uIoc_of_le (tent_nonneg N x)] at hy
        rw [Real.norm_eq_abs]
        exact hg x hx y ⟨hy.1.le, hy.2⟩)
    rwa [sub_zero, abs_of_nonneg (tent_nonneg N x)] at this
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
    (f := fun x => ∫ y in (0 : ℝ)..tent N x, g x y) (g := fun x => K * tent N x)
    (ae_of_all _ fun x hx => hin x ⟨hx.1.le, hx.2⟩)
    (((continuous_tent N).const_mul K).intervalIntegrable 0 1)
  beta_reduce at h
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_tent N hN] at h
  calc _ ≤ K * (1 / (4 * N)) := h
    _ = K / (4 * N) := by ring

end RicciFlow.MeasureTheory.TentGraphArea
