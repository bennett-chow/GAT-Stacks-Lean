/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Explicit calculations behind the Whitney extension for first derivatives

Source page: `geometric-measure-theory/whitney.html` ("Whitney extension for first
derivatives", Chapter 4 §3). The theorem there says: if `K ⊂ ℝ^m` is compact, `A` is continuous
on `K`, and the prediction error `|f(q) - L_p(q)|` of the affine maps
`L_p(x) = f(p) + A(p)(x - p)` is `o(|p - q|)` uniformly on `K`, then some `C¹` map `G` has
`G|_K = f` and `DG|_K = A`. **The extension theorem itself is not proved here.** This file
checks the explicit calculations of the page, item by item.

* Blend (`#proof` section, `#blend-jets` figure, `#linear` fold-out). The weight
  `w(x) = 3x² - 2x³` moves the tangent line `L₀ = 0` of `x²` at `0` to its tangent line
  `L₁(x) = 2x - 1` at `1`. The blend `G = (1 - w)L₀ + wL₁` has
  `G' = 2w + 6x(1 - x)(2x - 1)`: the averaged slope plus `w'(L₁ - L₀)`. Since `w'` vanishes at
  both ends, `G` has the jets of `x²` there (`blend_jets`). At `x = 1/4` the two parts are `5/16`
  and `-9/16` (the widget). With the linear weight `x` the end slopes are `-1` and `3`.
* One scale (`#pointwise` fold-out). For `p_j = 1/j` and `f(p_j) = (-1)^j/j²` the absolute
  secant slope between adjacent points (absolute difference of values over distance) is
  `(j+1)/j + j/(j+1) = 2 + 1/(j(j+1))`; the signed slope is `(-1)^j (2 + 1/(j(j+1)))`, starting
  at `-5/2`, so only the absolute values tend to `2`. The relative error at `0` is `1/j`. By
  the mean value theorem no differentiable `g` with these values has a derivative continuous at
  `0` with value `0` (`not_continuousAt_deriv_zero`).
* Bumps (`#scales` section): `b(x) = (max 0 (1 - |x - a|²/h²))²`. For `h > 0` it vanishes for
  `|x - a| ≥ h` (for `h = 0`, Lean's `x / 0 = 0` makes `b ≡ 1`). On a real inner product space,
  inside the open ball its derivative is `-4(1 - |x - a|²/h²)/h² · ⟪x - a, ·⟫`; the norm of this
  candidate derivative is `4(1 - |x - a|²/h²)|x - a|/h² ≤ 4/h` on the closed ball, but on the
  sphere it is not proved to be the derivative. And `b ≥ (1 - 1/64)² > 1/2` when
  `|x - a| ≤ h/8` (`#coverage`). Vanishing and coverage hold on any normed group.
* Scales (`#coverage`, `#packing`, `#derivative`, `#scale-picture`): the dyadic choice
  `h ≤ d/3 < 2h`; the retention rule `2h ≤ d(a) ≤ 7h`, which the center near `x` chosen in
  `retained_of_near` satisfies even strictly; supports give `h ≤ d(x) ≤ 8h` and
  `4/h ≤ 32/d`; the quotient bound `‖B⁻¹(Db - φ DB)‖ ≤ 64(1 + N)/d`; the rounding radius `h/8`
  and the cube count `(2 + 8√m)^m`; the one-dimensional lattice: for `K = {0}` the retained
  centers `ℓh/4` are those with `8 ≤ |ℓ| ≤ 28`, and `lattice_window` treats the positive ones
  `8 ≤ ℓ ≤ 28`, the only ones whose bumps can reach `x > 0`; and the window
  `j - 3 ≤ s ≤ j`.
* Constants (`#construct`, `#estimates`, `#cancel`, `#boundary`): `|x - p_i| ≤ 8d`,
  `|p - p_i| ≤ 9d`, the bound `17εd`, the cancellation bound `17NCε` and `(1 + 17NC)ε`, and the
  boundary constants `3εt` and `20εt`. These are stated as the scalar inequalities used on the
  page; the vector-valued sums of the construction are not formalized here. In the Scales item
  too, only the scalar and metric facts are proved: the partition of unity itself (`B > 1/2`,
  `Σ φᵢ = 1`, `‖DB‖ ≤ 32N/d`, local finiteness) is not, and the cube count is an arithmetic
  inequality, not a count of cubes.

Here `d(x)` is `Metric.infDist x K`, the distance to the set `K`.
-/

namespace RicciFlow.MeasureTheory.WhitneyBlendWeights

open Filter Topology Metric

/-! ### Two tangent lines -/

/-- The cubic weight `w(x) = 3x² - 2x³`. It equals `0` at `0` and `1` at `1`, and its derivative
`6x(1 - x)` vanishes at both ends. -/
def weight (x : ℝ) : ℝ := 3 * x ^ 2 - 2 * x ^ 3

/-- The blend `G = (1 - w)L₀ + wL₁` of the tangent lines `L₀ = 0` and `L₁(x) = 2x - 1` of `x²` at
`0` and `1`, with the cubic weight `w`. -/
def blend (x : ℝ) : ℝ := (1 - weight x) * 0 + weight x * (2 * x - 1)

/-- The blend of the same two lines with the linear weight `x` (the page's exercise). -/
def linearBlend (x : ℝ) : ℝ := (1 - x) * 0 + x * (2 * x - 1)

/-- The derivative of the cubic weight: `w'(x) = 6x(1 - x)`. -/
theorem hasDerivAt_weight (x : ℝ) : HasDerivAt weight (6 * x * (1 - x)) x := by
  have h := ((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 2)
  refine h.congr_deriv ?_
  norm_num
  ring

private theorem hasDerivAt_lineOne (x : ℝ) : HasDerivAt (fun y : ℝ => 2 * y - 1) 2 x :=
  (((hasDerivAt_id' (x := x)).const_mul (2 : ℝ)).sub_const 1).congr_deriv (by ring)

/-- The product rule for the blend: `G'(x) = 2w(x) + 6x(1 - x)(2x - 1)`. The first term is the
weighted average `(1 - w)L₀' + wL₁'` of the two slopes `0` and `2`; the second is the correction
`w'(x)(L₁(x) - L₀(x))`. -/
theorem hasDerivAt_blend (x : ℝ) :
    HasDerivAt blend (2 * weight x + 6 * x * (1 - x) * (2 * x - 1)) x := by
  have h := (((hasDerivAt_weight x).const_sub 1).mul
    (hasDerivAt_const (x := x) (c := (0 : ℝ)))).add ((hasDerivAt_weight x).mul
    (hasDerivAt_lineOne x))
  exact h.congr_deriv (by ring)

/-- The blend has the jets of `x²` at both ends: `G(0) = 0`, `G(1) = 1`, `G'(0) = 0`,
`G'(1) = 2`. This uses `w'(0) = w'(1) = 0`. -/
theorem blend_jets : blend 0 = 0 ∧ blend 1 = 1 ∧ HasDerivAt blend 0 0 ∧ HasDerivAt blend 2 1 :=
  ⟨by norm_num [blend, weight], by norm_num [blend, weight],
    (hasDerivAt_blend 0).congr_deriv (by norm_num [weight]),
    (hasDerivAt_blend 1).congr_deriv (by norm_num [weight])⟩

/-- The readings of the `#blend-jets` widget at `x = 1/4`: mean slope `2w(1/4) = 5/16`, correction
`6x(1 - x)(2x - 1) = -9/16` and derivative `G'(1/4) = -1/4`. -/
theorem blend_quarter :
    2 * weight (1 / 4) = 5 / 16 ∧ 6 * (1 / 4 : ℝ) * (1 - 1 / 4) * (2 * (1 / 4) - 1) = -9 / 16 ∧
      HasDerivAt blend (-1 / 4) (1 / 4) :=
  ⟨by norm_num [weight], by norm_num,
    (hasDerivAt_blend (1 / 4)).congr_deriv (by norm_num [weight])⟩

/-- The product rule for the linear-weight blend `x(2x - 1)`: the averaged slope `x · 2` plus the
term `w'(L₁ - L₀) = 1 · (2x - 1)`, which does not vanish at the ends. -/
theorem hasDerivAt_linearBlend (x : ℝ) :
    HasDerivAt linearBlend (x * 2 + 1 * (2 * x - 1)) x := by
  have h := (((hasDerivAt_id' (x := x)).const_sub 1).mul
    (hasDerivAt_const (x := x) (c := (0 : ℝ)))).add ((hasDerivAt_id' (x := x)).mul
    (hasDerivAt_lineOne x))
  exact h.congr_deriv (by ring)

/-- The exercise: with the linear weight the end values `0` and `1` are still right, but the end
slopes are `-1` and `3` instead of `0` and `2`. -/
theorem linearBlend_jets :
    linearBlend 0 = 0 ∧ linearBlend 1 = 1 ∧ HasDerivAt linearBlend (-1) 0 ∧
      HasDerivAt linearBlend 3 1 :=
  ⟨by norm_num [linearBlend], by norm_num [linearBlend],
    (hasDerivAt_linearBlend 0).congr_deriv (by norm_num),
    (hasDerivAt_linearBlend 1).congr_deriv (by norm_num)⟩

/-! ### One scale for the whole compact set -/

/-- The points `p_j = 1/j` of the `#pointwise` example (with `p_0 = 0` by Lean's convention). -/
noncomputable def pt (j : ℕ) : ℝ := 1 / (j : ℝ)

/-- The prescribed values `f(p_j) = (-1)^j / j²` of the `#pointwise` example. -/
noncomputable def val (j : ℕ) : ℝ := (-1) ^ j / (j : ℝ) ^ 2

/-- The absolute secant slope between adjacent points (absolute difference of the values over
their distance) is `(j+1)/j + j/(j+1)`: the values have opposite signs, so their absolute
difference is `1/j² + 1/(j+1)²`, and the points are `1/(j(j+1))` apart. The signed slope is
`(-1)^j` times this. -/
theorem slope_ratio_eq (j : ℕ) (hj : 1 ≤ j) :
    |val j - val (j + 1)| / |pt j - pt (j + 1)| = ((j : ℝ) + 1) / j + j / ((j : ℝ) + 1) := by
  have hJ : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have a : (j : ℝ) * (j : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hJ.ne'
  have b : ((j : ℝ) + 1) * ((j : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have h1 : val j - val (j + 1) = (-1) ^ j * ((j : ℝ)⁻¹ ^ 2 + ((j : ℝ) + 1)⁻¹ ^ 2) := by
    simp only [val, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, ← inv_pow]
    ring
  have h2 : pt j - pt (j + 1) = 1 / (j : ℝ) - 1 / ((j : ℝ) + 1) := by
    simp only [pt, Nat.cast_add, Nat.cast_one]
  have hD : 0 < 1 / (j : ℝ) - 1 / ((j : ℝ) + 1) :=
    sub_pos.2 (one_div_lt_one_div_of_lt hJ (by linarith))
  rw [h1, h2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (show (0 : ℝ) < (j : ℝ)⁻¹ ^ 2 + ((j : ℝ) + 1)⁻¹ ^ 2 by positivity),
    abs_of_pos hD, div_eq_iff hD.ne']
  linear_combination ((j : ℝ)⁻¹ + ((j : ℝ) + 1)⁻¹) * (b - a)

/-- The absolute secant slope exceeds `2` by exactly `1/(j(j+1))`. -/
theorem slope_ratio_sub_two (j : ℕ) (hj : 1 ≤ j) :
    ((j : ℝ) + 1) / j + j / ((j : ℝ) + 1) - 2 = 1 / ((j : ℝ) * ((j : ℝ) + 1)) := by
  have hJ : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have a : (j : ℝ) * (j : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hJ.ne'
  have b : ((j : ℝ) + 1) * ((j : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [one_div, mul_inv]
  linear_combination (1 + ((j : ℝ) + 1)⁻¹) * a + (1 - (j : ℝ)⁻¹) * b

/-- The absolute secant slopes between adjacent points tend to `2` (the signed slopes alternate
in sign). -/
theorem tendsto_slope_ratio :
    Tendsto (fun j : ℕ => ((j : ℝ) + 1) / j + j / ((j : ℝ) + 1)) atTop (𝓝 2) := by
  have h3 : Tendsto (fun j : ℕ => (1 + 1 / (j : ℝ)) + (j : ℝ) / ((j : ℝ) + 1)) atTop
      (𝓝 ((1 + 0) + 1)) :=
    (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 1)).add
      (tendsto_natCast_div_add_atTop 1)
  rw [show ((1 : ℝ) + 0) + 1 = 2 by norm_num] at h3
  refine h3.congr' (Eventually.mono (eventually_ge_atTop 1) fun j hj => ?_)
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change 1 + 1 / (j : ℝ) + (j : ℝ) / ((j : ℝ) + 1) = ((j : ℝ) + 1) / j + j / ((j : ℝ) + 1)
  rw [add_div, div_self hj0]

/-- At `0` the prescribed derivative is `0`, so `L_0 = 0`, and the relative prediction error at
`p_j` is `|f(p_j) - 0| / |p_j - 0| = 1/j` (both sides are `0` when `j = 0`). -/
theorem error_at_zero (j : ℕ) : |val j - 0| / |pt j - 0| = 1 / (j : ℝ) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [val, pt]
  · have hJ : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    rw [sub_zero, sub_zero, val, pt, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (pow_pos hJ 2), abs_of_pos (one_div_pos.2 hJ),
      div_eq_iff (one_div_pos.2 hJ).ne']
    ring

/-- Why one scale is needed. If `g` is differentiable on `ℝ` and `g(p_j) = f(p_j)` for all
`j ≥ 1`, then `g'` is not continuous at `0` with `g'(0) = 0`, although `0` is the prescribed
derivative at `0`. By the mean value theorem `g'` takes a value of absolute value
`(j+1)/j + j/(j+1) > 2` between `p_{j+1}` and `p_j`, at points tending to `0`. -/
theorem not_continuousAt_deriv_zero (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (hval : ∀ j : ℕ, 1 ≤ j → g (pt j) = val j) :
    ¬ (ContinuousAt (deriv g) 0 ∧ deriv g 0 = 0) := by
  rintro ⟨hc, h0⟩
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / δ)
  have hjpos : (0 : ℝ) < j := lt_trans (one_div_pos.2 hδ) hj
  have hj1 : 1 ≤ j := by
    have := Nat.cast_pos.mp hjpos
    omega
  have hab : pt (j + 1) < pt j := by
    simp only [pt, Nat.cast_add, Nat.cast_one]
    exact one_div_lt_one_div_of_lt hjpos (by linarith)
  obtain ⟨c, hcI, hcd⟩ := exists_deriv_eq_slope g hab hg.continuous.continuousOn
    hg.differentiableOn
  rw [hval j hj1, hval (j + 1) (by omega)] at hcd
  have hratio : 2 < |deriv g c| := by
    rw [hcd, abs_div, slope_ratio_eq j hj1]
    have h2 := slope_ratio_sub_two j hj1
    have hpos : 0 < 1 / ((j : ℝ) * ((j : ℝ) + 1)) := one_div_pos.2 (mul_pos hjpos (by linarith))
    linarith
  have hc0' : 0 < c := lt_trans (by simp only [pt]; positivity) hcI.1
  have hc0 : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc0']
    exact lt_trans hcI.2 ((one_div_lt hjpos hδ).mpr hj)
  have h1 := hδ' hc0
  rw [h0, Real.dist_eq, sub_zero] at h1
  linarith

/-! ### Bumps -/

section Bump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The bump `b(x) = (max 0 (1 - ‖x - a‖²/h²))²` of center `a` and radius `h`. For `h > 0` it
vanishes outside the open ball of radius `h` about `a` (`bump_eq_zero`); positivity inside is
evident from the formula but not stated here. For `h = 0`, Lean's `x / 0 = 0` gives `b ≡ 1`. -/
noncomputable def bump (a : E) (h : ℝ) (x : E) : ℝ := (max 0 (1 - ‖x - a‖ ^ 2 / h ^ 2)) ^ 2

/-- Inside the open ball `‖x - a‖ < h` the bump is differentiable with derivative
`-4(1 - ‖x - a‖²/h²)/h² · ⟪x - a, ·⟫`. (The behaviour on the sphere `‖x - a‖ = h` is not
considered here.) -/
theorem hasFDerivAt_bump (a x : E) (h : ℝ) (hx : ‖x - a‖ < h) :
    HasFDerivAt (bump a h)
      ((-4 * (1 - ‖x - a‖ ^ 2 / h ^ 2) / h ^ 2) • innerSL ℝ (x - a)) x := by
  have hN : HasFDerivAt (fun y : E => ‖y - a‖ ^ 2)
      (2 • (innerSL ℝ (x - a)).comp (ContinuousLinearMap.id ℝ E)) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a).norm_sq
  have hq : HasDerivAt (fun t : ℝ => (1 - t / h ^ 2) * (1 - t / h ^ 2))
      (-4 * (1 - ‖x - a‖ ^ 2 / h ^ 2) / h ^ 2 / 2) (‖x - a‖ ^ 2) := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t / h ^ 2) (-(1 / h ^ 2)) (‖x - a‖ ^ 2) :=
      ((hasDerivAt_id' (x := ‖x - a‖ ^ 2)).div_const (h ^ 2)).const_sub 1
    exact (h1.mul h1).congr_deriv (by ring)
  refine ((hq.comp_hasFDerivAt x hN).congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_iff_norm.2 hx)] with y hy
    have hy' := mem_ball_iff_norm.1 hy
    have hh : 0 < h := lt_of_le_of_lt (norm_nonneg _) hy'
    have hq0 : 0 ≤ 1 - ‖y - a‖ ^ 2 / h ^ 2 := by
      rw [sub_nonneg, div_le_one (pow_pos hh 2)]
      exact pow_le_pow_left₀ (norm_nonneg _) hy'.le 2
    change (max 0 (1 - ‖y - a‖ ^ 2 / h ^ 2)) ^ 2 =
      (1 - ‖y - a‖ ^ 2 / h ^ 2) * (1 - ‖y - a‖ ^ 2 / h ^ 2)
    rw [max_eq_right hq0, sq]
  · ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring

/-- The norm of the candidate derivative `-4(1 - ‖x - a‖²/h²)/h² · ⟪x - a, ·⟫` is
`4(1 - ‖x - a‖²/h²)‖x - a‖/h²` on the closed ball `‖x - a‖ ≤ h` (the page's formula). It is the
derivative of the bump inside the open ball (`hasFDerivAt_bump`); on the sphere this is not
proved here. -/
theorem norm_bump_deriv (a x : E) (h : ℝ) (hx : ‖x - a‖ ≤ h) :
    ‖(-4 * (1 - ‖x - a‖ ^ 2 / h ^ 2) / h ^ 2) • innerSL ℝ (x - a)‖ =
      4 * (1 - ‖x - a‖ ^ 2 / h ^ 2) * ‖x - a‖ / h ^ 2 := by
  have hq : 0 ≤ 1 - ‖x - a‖ ^ 2 / h ^ 2 := by
    rcases eq_or_ne h 0 with rfl | hh
    · simp
    · rw [sub_nonneg, div_le_one (lt_of_le_of_ne (sq_nonneg h) (pow_ne_zero 2 hh).symm)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
    abs_of_nonneg hq, abs_of_nonneg (sq_nonneg h), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  ring

/-- The scalar bound behind `‖Db‖ ≤ 4/h`: for `h > 0` and `0 ≤ s ≤ h`,
`4(1 - s²/h²)s/h² ≤ 4/h`, since `0 ≤ 1 - s²/h² ≤ 1` and `s/h² ≤ 1/h`. -/
theorem bump_deriv_scalar_le (h s : ℝ) (hh : 0 < h) (hs0 : 0 ≤ s) (hs : s ≤ h) :
    4 * (1 - s ^ 2 / h ^ 2) * s / h ^ 2 ≤ 4 / h := by
  have hq0 : 0 ≤ 1 - s ^ 2 / h ^ 2 := by
    rw [sub_nonneg, div_le_one (pow_pos hh 2)]
    exact pow_le_pow_left₀ hs0 hs 2
  have hsh : s / h ^ 2 ≤ 1 / h := by
    rw [div_le_div_iff₀ (pow_pos hh 2) hh]
    nlinarith
  have hq1 : 0 ≤ s ^ 2 / h ^ 2 := by positivity
  calc 4 * (1 - s ^ 2 / h ^ 2) * s / h ^ 2 = 4 * (1 - s ^ 2 / h ^ 2) * (s / h ^ 2) := by ring
    _ ≤ 4 * 1 * (1 / h) :=
        mul_le_mul (by linarith) hsh (div_nonneg hs0 (sq_nonneg h)) (by norm_num)
    _ = 4 / h := by ring

/-- Inside the open ball the derivative of the bump has norm at most `4/h`. -/
theorem norm_fderiv_bump_le (a x : E) (h : ℝ) (hx : ‖x - a‖ < h) :
    ‖fderiv ℝ (bump a h) x‖ ≤ 4 / h := by
  have hh : 0 < h := lt_of_le_of_lt (norm_nonneg _) hx
  rw [(hasFDerivAt_bump a x h hx).fderiv, norm_bump_deriv a x h hx.le]
  exact bump_deriv_scalar_le h ‖x - a‖ hh (norm_nonneg _) hx.le

end Bump

/-! The next two statements only use the norm, so they are stated on any normed group. The
original versions with an `InnerProductSpace ℝ E` binder are recovered in the checks file. -/

/-- For `h > 0` the bump vanishes when `‖x - a‖ ≥ h`. -/
theorem bump_eq_zero {E : Type*} [NormedAddCommGroup E]
    (a x : E) (h : ℝ) (hh : 0 < h) (hx : h ≤ ‖x - a‖) : bump a h x = 0 := by
  have h1 : 1 ≤ ‖x - a‖ ^ 2 / h ^ 2 :=
    (one_le_div (pow_pos hh 2)).2 (pow_le_pow_left₀ hh.le hx 2)
  unfold bump
  rw [max_eq_left (by linarith : 1 - ‖x - a‖ ^ 2 / h ^ 2 ≤ 0)]
  norm_num

/-- Coverage: if `‖x - a‖ ≤ h/8` then `b(x) ≥ (1 - 1/64)²`. -/
theorem bump_coverage {E : Type*} [NormedAddCommGroup E]
    (a x : E) (h : ℝ) (hx : ‖x - a‖ ≤ h / 8) :
    (1 - 1 / 64 : ℝ) ^ 2 ≤ bump a h x := by
  have hn : ‖x - a‖ ^ 2 ≤ 1 / 64 * h ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg (x - a)) hx 2]
  have hq : ‖x - a‖ ^ 2 / h ^ 2 ≤ 1 / 64 := div_le_of_le_mul₀ (sq_nonneg h) (by norm_num) hn
  unfold bump
  exact pow_le_pow_left₀ (by norm_num) (le_trans (by linarith) (le_max_right 0 _)) 2


/-- The coverage constant exceeds one half: `(1 - 1/64)² > 1/2`. -/
theorem half_lt_coverage_const : (1 / 2 : ℝ) < (1 - 1 / 64) ^ 2 := by norm_num

/-! ### Scales and centers -/

/-- For `d > 0` there is a power of two `h = 2^j` (`j ∈ ℤ`) with `h ≤ d/3 < 2h`. -/
theorem exists_dyadic_scale (d : ℝ) (hd : 0 < d) :
    ∃ j : ℤ, (2 : ℝ) ^ j ≤ d / 3 ∧ d / 3 < 2 * (2 : ℝ) ^ j := by
  obtain ⟨n, hn⟩ := exists_mem_Ico_zpow (show 0 < d / 3 by positivity) one_lt_two
  refine ⟨n, hn.1, ?_⟩
  have h2 := hn.2
  rwa [zpow_add_one₀ two_ne_zero, mul_comm] at h2

section Scales

variable {X : Type*} [PseudoMetricSpace X]

/-- Retained centers (`#coverage`). If `3h ≤ d(x) < 6h` and `dist x a ≤ h/8`, then
`2h < d(a) < 7h`, so `a` satisfies the retention rule `2h ≤ d(a) ≤ 7h` (here even strictly),
because `d = infDist · K` is `1`-Lipschitz. (`h > 0` follows from
`3h < 6h`.) -/
theorem retained_of_near (K : Set X) (x a : X) (h : ℝ)
    (h3 : 3 * h ≤ infDist x K) (h6 : infDist x K < 6 * h) (hxa : dist x a ≤ h / 8) :
    2 * h < infDist a K ∧ infDist a K < 7 * h := by
  have e1 := Metric.infDist_le_infDist_add_dist (x := a) (y := x) (s := K)
  have e2 := Metric.infDist_le_infDist_add_dist (x := x) (y := a) (s := K)
  rw [dist_comm] at e1
  constructor <;> linarith

/-- Supports (`#packing`). If `x` lies in the closed support `dist x a ≤ h` of a retained bump,
`2h ≤ d(a) ≤ 7h`, then `h ≤ d(x) ≤ 8h`. -/
theorem support_distance_bounds (K : Set X) (x a : X) (h : ℝ) (hxa : dist x a ≤ h)
    (h2 : 2 * h ≤ infDist a K) (h7 : infDist a K ≤ 7 * h) :
    h ≤ infDist x K ∧ infDist x K ≤ 8 * h := by
  have e1 := Metric.infDist_le_infDist_add_dist (x := a) (y := x) (s := K)
  have e2 := Metric.infDist_le_infDist_add_dist (x := x) (y := a) (s := K)
  rw [dist_comm] at e1
  constructor <;> linarith

/-- Centers (`#construct`). If `dist x a ≤ h`, `q` is a point with `dist a q ≤ 7h` (a nearest
point of `K` to a retained center), `h ≤ d` and `dist x p ≤ d`, then `dist x q ≤ 8d` and
`dist p q ≤ 9d`. -/
theorem center_distance_bounds (x a p q : X) (h d : ℝ) (hxa : dist x a ≤ h)
    (haq : dist a q ≤ 7 * h) (hhd : h ≤ d) (hxp : dist x p ≤ d) :
    dist x q ≤ 8 * d ∧ dist p q ≤ 9 * d := by
  have e1 := dist_triangle x a q
  have e2 := dist_triangle p x q
  rw [dist_comm p x] at e2
  constructor <;> linarith

end Scales

/-- Rounding: on the lattice of spacing `h/(4√m)` in `ℝ^m` (`m ≥ 1`), rounding every coordinate
moves a point by at most `√m · (h/(4√m))/2 = h/8`. -/
theorem rounding_radius (m : ℕ) (hm : 1 ≤ m) (h : ℝ) :
    √(m : ℝ) * (h / (4 * √(m : ℝ)) / 2) = h / 8 := by
  have hs : √(m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by omega))
  rw [eq_div_iff (by norm_num : (8 : ℝ) ≠ 0), div_div, mul_div_assoc', div_mul_eq_mul_div,
    div_eq_iff (by positivity)]
  ring

/-- Packing: a cube of side `2h` meets at most `2h/(h/(4√m)) + 1 ≤ 2 + 8√m` lattice points per
axis, hence at most `(2 + 8√m)^m` lattice points. -/
theorem cube_count_le (m : ℕ) (h : ℝ) :
    (2 * h / (h / (4 * √(m : ℝ))) + 1) ^ m ≤ (2 + 8 * √(m : ℝ)) ^ m := by
  have key : 0 ≤ 2 * h / (h / (4 * √(m : ℝ))) ∧
      2 * h / (h / (4 * √(m : ℝ))) ≤ 8 * √(m : ℝ) := by
    rcases eq_or_ne h 0 with rfl | hh
    · simp only [mul_zero, zero_div]
      exact ⟨le_rfl, by positivity⟩
    · have e : 2 * h / (h / (4 * √(m : ℝ))) = 8 * √(m : ℝ) := by
        rw [div_div_eq_mul_div, div_eq_iff hh]
        ring
      rw [e]
      exact ⟨by positivity, le_rfl⟩
  exact pow_le_pow_left₀ (by linarith [key.1]) (by linarith [key.2]) m

/-- Derivative bound on a support (`#derivative`): if `0 < d ≤ 8h` then `4/h ≤ 32/d`. -/
theorem four_div_le_of_support (h d : ℝ) (hd0 : 0 < d) (hd : d ≤ 8 * h) :
    4 / h ≤ 32 / d := by
  have hh : 0 < h := by linarith
  rw [div_le_div_iff₀ hh hd0]
  linarith

/-- The quotient rule estimate (`#derivative`): with `B > 1/2`, `0 ≤ φ ≤ 1`, `‖Db‖ ≤ 32/d` and
`‖DB‖ ≤ 32N/d`, the derivative `Dφ = B⁻¹(Db - φ DB)` of `φ = b/B` has norm at most
`2(32/d + 32N/d) = 64(1 + N)/d`. Here `u` stands for `Db` and `U` for `DB`. -/
theorem quotient_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B φ d N : ℝ) (u U : F) (hB : 1 / 2 < B) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (hu : ‖u‖ ≤ 32 / d) (hU : ‖U‖ ≤ 32 * N / d) :
    ‖B⁻¹ • (u - φ • U)‖ ≤ 64 * (1 + N) / d := by
  have hB0 : 0 < B := by linarith
  have hBi : B⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hB0 two_pos]
    linarith
  have hU0 : 0 ≤ ‖U‖ := norm_nonneg _
  have h1 : ‖u - φ • U‖ ≤ 32 / d + 32 * N / d := by
    calc ‖u - φ • U‖ ≤ ‖u‖ + ‖φ • U‖ := norm_sub_le _ _
      _ = ‖u‖ + φ * ‖U‖ := by rw [norm_smul, Real.norm_of_nonneg hφ0]
      _ ≤ 32 / d + 32 * N / d := by nlinarith
  calc ‖B⁻¹ • (u - φ • U)‖ = B⁻¹ * ‖u - φ • U‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hB0.le)]
    _ ≤ 2 * (32 / d + 32 * N / d) := mul_le_mul hBi h1 (norm_nonneg _) (by norm_num)
    _ = 64 * (1 + N) / d := by ring

/-- The one-dimensional lattice of `#scale-picture` (`K = {0}`, spacing `h/4`), positive
side: a center `ℓh/4 > 0` is retained, `2h ≤ ℓh/4 ≤ 7h`, exactly when `8 ≤ ℓ ≤ 28`. The full
retained window is `8 ≤ |ℓ| ≤ 28` (for example `-2h` is retained too); only the positive centers
can contribute at points `x > 0`, since the bumps have radius `h`. -/
theorem lattice_window (ℓ : ℤ) (h : ℝ) (hh : 0 < h) :
    (2 * h ≤ ℓ * h / 4 ∧ ℓ * h / 4 ≤ 7 * h) ↔ (8 ≤ ℓ ∧ ℓ ≤ 28) := by
  constructor
  · rintro ⟨h1, h2⟩
    have a1 : (8 : ℝ) ≤ ℓ := by nlinarith
    have a2 : (ℓ : ℝ) ≤ 28 := by nlinarith
    exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
  · rintro ⟨h1, h2⟩
    have a1 : (8 : ℝ) ≤ ℓ := by exact_mod_cast h1
    have a2 : (ℓ : ℝ) ≤ 28 := by exact_mod_cast h2
    constructor <;> nlinarith

/-- The window of `#scale-picture`: for `h = 2^{-j}` and `x = 2^{-s}` (real `j`, `s`),
`h ≤ x ≤ 8h` exactly when `j - 3 ≤ s ≤ j`. -/
theorem dyadic_window (j s : ℝ) :
    ((2 : ℝ) ^ (-j) ≤ (2 : ℝ) ^ (-s) ∧ (2 : ℝ) ^ (-s) ≤ 8 * (2 : ℝ) ^ (-j)) ↔
      (j - 3 ≤ s ∧ s ≤ j) := by
  have h8 : 8 * (2 : ℝ) ^ (-j) = (2 : ℝ) ^ (3 - j) := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  rw [h8, Real.rpow_le_rpow_left_iff one_lt_two, Real.rpow_le_rpow_left_iff one_lt_two]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ### Constants of the estimates -/

/-- The bound `17εd` (`#estimates`): the two error terms are at most `ε r₁` and `ε r₂` with
`r₁ = |p_i - p| ≤ 9d` and `r₂ = |x - p_i| ≤ 8d`; together at most `17εd`. -/
theorem affine_comparison_le (ε d r₁ r₂ e₁ e₂ : ℝ) (hε : 0 ≤ ε) (he₁ : e₁ ≤ ε * r₁)
    (he₂ : e₂ ≤ ε * r₂) (hr₁ : r₁ ≤ 9 * d) (hr₂ : r₂ ≤ 8 * d) :
    e₁ + e₂ ≤ 17 * ε * d := by
  have k1 := mul_le_mul_of_nonneg_left hr₁ hε
  have k2 := mul_le_mul_of_nonneg_left hr₂ hε
  linarith

/-- The cancellation (`#cancel`): a sum of at most `N` terms `c_i e_i` with
`|c_i| ≤ C/d` (the weight derivatives) and `|e_i| ≤ 17εd` (the affine differences) is at most
`17NCε` in absolute value; the factor `d` cancels. -/
theorem cancel_sum_le {ι : Type*} (s : Finset ι) (N : ℕ) (hs : s.card ≤ N) (c e : ι → ℝ)
    (C ε d : ℝ) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hc : ∀ i ∈ s, |c i| ≤ C / d)
    (he : ∀ i ∈ s, |e i| ≤ 17 * ε * d) :
    |(∑ i ∈ s, c i * e i)| ≤ 17 * N * C * ε := by
  have hterm : ∀ i ∈ s, |c i * e i| ≤ 17 * C * ε := by
    intro i hi
    rw [abs_mul]
    have hCd : 0 ≤ C / d := le_trans (abs_nonneg _) (hc i hi)
    calc |c i| * |e i| ≤ C / d * (17 * ε * d) :=
          mul_le_mul (hc i hi) (he i hi) (abs_nonneg _) hCd
      _ ≤ 17 * C * ε := by
          rcases eq_or_ne d 0 with hd | hd
          · rw [hd, div_zero, zero_mul]
            positivity
          · have k : C / d * (17 * ε * d) = 17 * C * ε * (d / d) := by ring
            rw [k, div_self hd, mul_one]
  calc |(∑ i ∈ s, c i * e i)| ≤ ∑ i ∈ s, |c i * e i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, 17 * C * ε := Finset.sum_le_sum hterm
    _ = s.card * (17 * C * ε) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * (17 * C * ε) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
    _ = 17 * N * C * ε := by ring

/-- The derivative estimate (`#cancel`): if the weighted average `y` of the `A(p_i)v` is within
`ε` of `A(p)v` and the cancelled sum `z` is at most `17NCε`, then
`|y + z - A(p)v| ≤ (1 + 17NC)ε`. -/
theorem derivative_error_le (N C ε y z A : ℝ) (hy : |y - A| ≤ ε)
    (hz : |z| ≤ 17 * N * C * ε) :
    |y + z - A| ≤ (1 + 17 * N * C) * ε := by
  calc |y + z - A| = |y - A + z| := by rw [add_sub_right_comm]
    _ ≤ |y - A| + |z| := abs_add_le _ _
    _ ≤ ε + 17 * N * C * ε := add_le_add hy hz
    _ = (1 + 17 * N * C) * ε := by ring

/-- Changing the base point (`#boundary`): with `d ≤ t` and `r = |p - q| ≤ d + t`, the errors
`e₁ ≤ εr` and `e₂ ≤ εd` add up to at most `3εt`. -/
theorem boundary_change_le (ε d t r e₁ e₂ : ℝ) (hε : 0 ≤ ε) (hdt : d ≤ t) (hr : r ≤ d + t)
    (he₁ : e₁ ≤ ε * r) (he₂ : e₂ ≤ ε * d) :
    e₁ + e₂ ≤ 3 * ε * t := by
  have k1 := mul_le_mul_of_nonneg_left hr hε
  have k2 := mul_le_mul_of_nonneg_left hdt hε
  linarith

/-- The final constant (`#boundary`): `17εd + 3εt ≤ 20εt` when `d ≤ t`. -/
theorem boundary_total_le (ε d t e₁ e₂ : ℝ) (hε : 0 ≤ ε) (hdt : d ≤ t)
    (he₁ : e₁ ≤ 17 * ε * d) (he₂ : e₂ ≤ 3 * ε * t) :
    e₁ + e₂ ≤ 20 * ε * t := by
  have k := mul_le_mul_of_nonneg_left hdt hε
  linarith

end RicciFlow.MeasureTheory.WhitneyBlendWeights
