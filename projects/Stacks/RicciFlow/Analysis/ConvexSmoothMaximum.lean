/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.Convex.Function

/-!
# Convex joins and a convexity-preserving maximum

This file checks the one-variable steps of "A closed example with infinitely many turns"
(ricciflow.org, `geometric-analysis/harmonic-maps/turns.html`: the fold-outs `#join`, `#maximum`
and `#sign`). There the warping function `b` of a disk metric `dr² + b(r)² dφ²` is built as
`b = r` up to a radius `α`, then the line `α + m (r - α)` up to a radius `R₁`, then `sinh r`,
and the two corners are smoothed by a convexity-preserving maximum.

## Slopes and joins

* `sinh_div_self_mem`: for `R > 0`, `1 < sinh R / R < cosh R`. The proof uses the mean value
  theorem: `sinh R / R = cosh ξ` for some `ξ ∈ (0, R)`.
* `joinSlope R α = (sinh R - α) / (R - α)` is the slope of the line through `(α, α)` and
  `(R, sinh R)`. `joinSlope_sub_one` gives `joinSlope R α - 1 = (sinh R - R) / (R - α)`.
* The page asks for `α > 0` "sufficiently small". We give an explicit bound:
  `alphaBound R = (R cosh R - sinh R) / (cosh R - 1)`. By `joinSlope_mem`, if `R > 0` and
  `α < alphaBound R`, then `0 < alphaBound R < R` and `1 < joinSlope R α < cosh R`. So the slope
  jumps upward at both corners. For `R = 1` the bound is about `0.677` (a numerical value,
  not proved here).
* `max_self_line`: if `m ≥ 1`, then `max r (α + m (r - α))` is `r` for `r ≤ α` and the line for
  `r > α`.
* `max_line_sinh_of_le` and `max_line_sinh_of_ge` describe the corner at `R`. Let
  `ℓ(r) = sinh R + m (r - R)`. If `0 ≤ R ≤ r` and `m ≤ cosh R`, then `max (ℓ r) (sinh r) = sinh r`.
  If `0 ≤ r ≤ R` and `m ≤ cosh r`, then `max (ℓ r) (sinh r) = ℓ r`. When `m < cosh R`, the
  second case covers a left neighbourhood of `R` by continuity of `cosh`; that neighbourhood
  statement is not proved here. `line_eq_tangent_form` shows that `α + joinSlope R α (r - α)`
  is this line `ℓ` with `m = joinSlope R α`.

## The mollified absolute value

Let `η : ℝ → ℝ` be nonnegative, even and integrable, with `∫ η = 1` and `η y = 0` when
`ε ≤ |y|`. This is the predicate `IsMollifier ε η`. The page also takes `η` smooth. We do not
need smoothness, and we do not prove the smoothness of `mollAbs η` here. Put
`mollAbs η v = ∫ |v - y| η(y) dy`, the page's `m_ε`. We prove:

* `abs_le_mollAbs`: `|v| ≤ mollAbs η v`. We have `∫ (v - y) η = v` because `∫ y η = 0` by
  evenness, and the absolute value of an integral is at most the integral of the absolute value.
* `mollAbs_eq_abs`: `mollAbs η v = |v|` when `ε ≤ |v|`. On the support of `η` the number
  `v - y` has the sign of `v`.
* `abs_mollAbs_sub_le`: `mollAbs η` is `1`-Lipschitz.
* `convexOn_mollAbs`: `mollAbs η` is convex on `ℝ`.

## The smooth maximum

Put `smoothMax η a b = (a + b + mollAbs η (a - b)) / 2`, the page's `M_ε(a, b)`. We prove
`max a b ≤ smoothMax η a b` (`max_le_smoothMax`), equality when `ε ≤ |a - b|`
(`smoothMax_eq_max`), and that `x ↦ smoothMax η (f x) (g x)` is convex on `s` when `f` and `g`
are convex on `s` (`convexOn_smoothMax_comp`). The convexity proof uses that `smoothMax η` is
nondecreasing in each argument and jointly convex. It does not use derivatives. The page's
second-derivative formula for the composite is not proved here.

A different smooth maximum, `smoothMax` from Ziyang Qin's `DifferentialGeometry` library, is
used on the site in `Real.smoothMax_eq_right`, `Real.smoothMax_eq_left` (`MaximumGerm.lean`) and
`Real.leviTest_smoothMax` (`LeviMaximum.lean`). That function is smooth. The function here is the
page's explicit construction, and this module imports Mathlib only.

## Radial Hessian

`radial_hessian_entries_nonneg`: for `0 ≤ r`, `0 ≤ b` and `0 ≤ b'` we have `0 < cosh r` and
`0 ≤ sinh r * b' / b`. On the page these are the radial and angular Hessian entries `v''` and
`v' b' / b` of `v = cosh r` for the metric `dr² + b² dφ²`. The Hessian formula itself is not
proved here.
-/

namespace RicciFlow.Analysis.ConvexSmoothMaximum

open MeasureTheory

/-! ### Slopes and joins -/

/-- For `R > 0` the mean slope `sinh R / R` of `sinh` on `[0, R]` lies strictly between the
slopes `1 = cosh 0` and `cosh R` at the two ends. -/
theorem sinh_div_self_mem {R : ℝ} (hR : 0 < R) :
    1 < Real.sinh R / R ∧ Real.sinh R / R < Real.cosh R := by
  obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope (f := Real.sinh) (a := 0) (b := R) hR
    Real.continuous_sinh.continuousOn Real.differentiable_sinh.differentiableOn
  rw [Real.deriv_sinh, Real.sinh_zero, sub_zero, sub_zero] at hd
  rw [← hd]
  refine ⟨Real.one_lt_cosh.mpr hξ.1.ne', Real.cosh_lt_cosh.mpr ?_⟩
  rw [abs_of_pos hξ.1, abs_of_pos hR]
  exact hξ.2

/-- The slope `(sinh R - α) / (R - α)` of the line through `(α, α)` and `(R, sinh R)`. On the
page this is `m`, with `R = R₁`. -/
noncomputable def joinSlope (R α : ℝ) : ℝ := (Real.sinh R - α) / (R - α)

/-- An explicit bound replacing "`α` sufficiently small":
`alphaBound R = (R cosh R - sinh R) / (cosh R - 1)`. -/
noncomputable def alphaBound (R : ℝ) : ℝ :=
  (R * Real.cosh R - Real.sinh R) / (Real.cosh R - 1)

/-- The defining relation `joinSlope R α * (R - α) = sinh R - α`, for `α ≠ R`. -/
theorem joinSlope_mul {R α : ℝ} (h : α ≠ R) :
    joinSlope R α * (R - α) = Real.sinh R - α :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))

/-- The excess of the slope over `1`: `joinSlope R α - 1 = (sinh R - R) / (R - α)` for `α ≠ R`.
Its positivity for `0 < R` and `α < R` (because `R < sinh R`) is not proved here as a separate
statement. -/
theorem joinSlope_sub_one {R α : ℝ} (h : α ≠ R) :
    joinSlope R α - 1 = (Real.sinh R - R) / (R - α) := by
  rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm h))]
  linear_combination joinSlope_mul h

/-- The slope choice. If `R > 0` and `α < alphaBound R`, then `0 < alphaBound R < R`, and
`1 < joinSlope R α < cosh R`. The lower bound uses `R < sinh R` and `α < R`. The upper bound is
equivalent to `α (cosh R - 1) < R cosh R - sinh R`, which is the hypothesis on `α`. -/
theorem joinSlope_mem {R α : ℝ} (hR : 0 < R) (hα : α < alphaBound R) :
    0 < alphaBound R ∧ alphaBound R < R ∧ 1 < joinSlope R α ∧ joinSlope R α < Real.cosh R := by
  have hc : 0 < Real.cosh R - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hR.ne')
  have hs : R < Real.sinh R := Real.self_lt_sinh_iff.mpr hR
  have hsc : Real.sinh R < R * Real.cosh R := by
    have h := (sinh_div_self_mem hR).2
    rwa [div_lt_iff₀ hR, mul_comm] at h
  have hB : alphaBound R < R := by
    unfold alphaBound
    rw [div_lt_iff₀ hc, mul_sub, mul_one]
    linarith
  have hαR : 0 < R - α := by linarith
  refine ⟨div_pos (by linarith) hc, hB, ?_, ?_⟩
  · unfold joinSlope
    rw [lt_div_iff₀ hαR]
    linarith
  · unfold joinSlope
    rw [div_lt_iff₀ hαR]
    unfold alphaBound at hα
    rw [lt_div_iff₀ hc] at hα
    nlinarith

/-- The middle piece `α + m (r - α)` with `m = joinSlope R α` is the line of slope `m` through
`(R, sinh R)`, for `α ≠ R`. -/
theorem line_eq_tangent_form {R α : ℝ} (h : α ≠ R) (r : ℝ) :
    α + joinSlope R α * (r - α) = Real.sinh R + joinSlope R α * (r - R) := by
  linear_combination joinSlope_mul h

/-- The corner at `α`: for a slope `m ≥ 1`, the maximum of `r` and the line `α + m (r - α)` is
`r` for `r ≤ α` and the line for `r > α`. -/
theorem max_self_line {α m : ℝ} (hm : 1 ≤ m) (r : ℝ) :
    max r (α + m * (r - α)) = if r ≤ α then r else α + m * (r - α) := by
  split_ifs with h
  · have := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr h)
    exact max_eq_left (by nlinarith)
  · have := mul_nonneg (sub_nonneg.mpr hm) (sub_pos.mpr (not_le.mp h)).le
    exact max_eq_right (by nlinarith)

/-- A slope bound for `sinh`: if `0 ≤ a ≤ b` and `m ≤ cosh a`, then
`m (b - a) ≤ sinh b - sinh a`. By the mean value theorem the right side is `cosh ξ (b - a)` with
`a < ξ < b`, and `cosh` is increasing on `[0, ∞)`. -/
theorem mul_sub_le_sinh_sub {a b m : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hm : m ≤ Real.cosh a) :
    m * (b - a) ≤ Real.sinh b - Real.sinh a := by
  rcases hab.eq_or_lt with h | h
  · subst h
    simp
  obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope (f := Real.sinh) h
    Real.continuous_sinh.continuousOn Real.differentiable_sinh.differentiableOn
  rw [Real.deriv_sinh] at hd
  have hba : 0 < b - a := sub_pos.mpr h
  have hcξ : Real.cosh a ≤ Real.cosh ξ := by
    rw [Real.cosh_le_cosh, abs_of_nonneg ha, abs_of_nonneg (ha.trans hξ.1.le)]
    exact hξ.1.le
  rw [eq_div_iff hba.ne'] at hd
  have := mul_le_mul_of_nonneg_right (hm.trans hcξ) hba.le
  linarith

/-- The corner at `R`, right side: if `0 ≤ R ≤ r` and `m ≤ cosh R`, the line
`sinh R + m (r - R)` lies below `sinh r`, so the maximum is `sinh r`. -/
theorem max_line_sinh_of_le {R m r : ℝ} (hR : 0 ≤ R) (hRr : R ≤ r) (hm : m ≤ Real.cosh R) :
    max (Real.sinh R + m * (r - R)) (Real.sinh r) = Real.sinh r :=
  max_eq_right (by linarith [mul_sub_le_sinh_sub hR hRr hm])

/-- The corner at `R`, left side: if `0 ≤ r ≤ R` and `m ≤ cosh r`, then `sinh r` lies below the
line `sinh R + m (r - R)`, so the maximum is the line. -/
theorem max_line_sinh_of_ge {R m r : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (hm : m ≤ Real.cosh r) :
    max (Real.sinh R + m * (r - R)) (Real.sinh r) = Real.sinh R + m * (r - R) := by
  have := mul_sub_le_sinh_sub hr hrR hm
  exact max_eq_left (by nlinarith)

/-! ### The mollified absolute value -/

/-- `η` is an even probability density supported in `[-ε, ε]`: it is nonnegative, even,
integrable, has integral `1`, and vanishes where `ε ≤ |y|`. Smoothness is not required. -/
structure IsMollifier (ε : ℝ) (η : ℝ → ℝ) : Prop where
  /-- `η` is nonnegative. -/
  nonneg : ∀ y, 0 ≤ η y
  /-- `η` is even. -/
  even : ∀ y, η (-y) = η y
  /-- `η` is Lebesgue integrable. -/
  integrable : Integrable η
  /-- `η` has total integral `1`. -/
  integral_eq_one : (∫ y, η y) = 1
  /-- `η` vanishes outside `(-ε, ε)`. -/
  eq_zero_of_le_abs : ∀ y, ε ≤ |y| → η y = 0

/-- The mollified absolute value `mollAbs η v = ∫ |v - y| η(y) dy`, the page's `m_ε(v)`. -/
noncomputable def mollAbs (η : ℝ → ℝ) (v : ℝ) : ℝ := ∫ y, |v - y| * η y

namespace IsMollifier

variable {ε : ℝ} {η : ℝ → ℝ}

/-- Where `η y ≠ 0` we have `|y| < ε`. -/
theorem abs_lt_of_ne_zero (hη : IsMollifier ε η) {y : ℝ} (hy : η y ≠ 0) : |y| < ε :=
  not_le.mp fun h => hy (hη.eq_zero_of_le_abs y h)

/-- A continuous `g` bounded by `C` on `(-ε, ε)` gives an integrable product `g η`. -/
theorem integrable_mul (hη : IsMollifier ε η) {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ y, |y| < ε → |g y| ≤ C) : Integrable (fun y => g y * η y) := by
  refine Integrable.mono' (hη.integrable.const_mul C)
    (hg.aestronglyMeasurable.mul hη.integrable.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη.nonneg y)]
  by_cases hy : η y = 0
  · simp [hy]
  · exact mul_le_mul_of_nonneg_right (hC y (hη.abs_lt_of_ne_zero hy)) (hη.nonneg y)

/-- The integrand of `mollAbs η v` is integrable. -/
theorem integrable_abs_sub_mul (hη : IsMollifier ε η) (v : ℝ) :
    Integrable (fun y => |v - y| * η y) :=
  hη.integrable_mul (g := fun y => |v - y|) (by fun_prop) (C := |v| + ε) fun y hy => by
    rw [abs_abs]
    linarith [abs_sub v y]

/-- The first moment vanishes: `∫ y η(y) dy = 0`, by evenness of `η`. -/
theorem integral_mul_self_eq_zero (hη : IsMollifier ε η) : (∫ y, y * η y) = 0 := by
  have h := integral_neg_eq_self (fun y => y * η y) volume
  simp only [hη.even, neg_mul, integral_neg] at h
  linarith

/-- `∫ (v - y) η(y) dy = v`, from `∫ η = 1` and `∫ y η(y) dy = 0`. -/
theorem integral_sub_mul (hη : IsMollifier ε η) (v : ℝ) : (∫ y, (v - y) * η y) = v := by
  have h1 : Integrable fun y => v * η y := hη.integrable.const_mul v
  have h2 : Integrable fun y => y * η y :=
    hη.integrable_mul (g := fun y => y) continuous_id fun _ hy => hy.le
  simp_rw [sub_mul]
  rw [integral_sub h1 h2, integral_const_mul, hη.integral_eq_one, hη.integral_mul_self_eq_zero]
  ring

end IsMollifier

/-- `|v| ≤ mollAbs η v`: the integral of `|v - y| η(y)` is at least the absolute value of the
integral of `(v - y) η(y)`, which is `v` (this uses evenness of `η` and `∫ η = 1`). -/
theorem abs_le_mollAbs {ε : ℝ} {η : ℝ → ℝ} (hη : IsMollifier ε η) (v : ℝ) :
    |v| ≤ mollAbs η v := by
  unfold mollAbs
  calc |v| = |∫ y, (v - y) * η y| := by rw [hη.integral_sub_mul]
    _ ≤ ∫ y, |(v - y) * η y| := abs_integral_le_integral_abs
    _ = ∫ y, |v - y| * η y := by
        congr 1
        ext y
        rw [abs_mul, abs_of_nonneg (hη.nonneg y)]

/-- `mollAbs η v = |v|` when `ε ≤ |v|`: on the support of `η` we have `|y| < ε ≤ |v|`, so
`v - y` has the sign of `v`, and the integral is `±∫ (v - y) η = ±v`. -/
theorem mollAbs_eq_abs {ε : ℝ} {η : ℝ → ℝ} (hη : IsMollifier ε η) {v : ℝ} (hv : ε ≤ |v|) :
    mollAbs η v = |v| := by
  unfold mollAbs
  rcases le_or_gt 0 v with h0 | h0
  · rw [abs_of_nonneg h0] at hv ⊢
    conv_rhs => rw [← hη.integral_sub_mul v]
    congr 1
    ext y
    by_cases hy : η y = 0
    · simp [hy]
    · have := hη.abs_lt_of_ne_zero hy
      rw [abs_of_nonneg (by linarith [le_abs_self y])]
  · rw [abs_of_neg h0] at hv ⊢
    conv_rhs => rw [← hη.integral_sub_mul v, ← integral_neg]
    congr 1
    ext y
    by_cases hy : η y = 0
    · simp [hy]
    · have := hη.abs_lt_of_ne_zero hy
      rw [abs_of_nonpos (by linarith [neg_abs_le y])]
      ring

/-- `mollAbs η` is `1`-Lipschitz: `|mollAbs η v - mollAbs η w| ≤ |v - w|`. Under the integral,
`||v - y| - |w - y|| ≤ |v - w|`, and `∫ η = 1`. -/
theorem abs_mollAbs_sub_le {ε : ℝ} {η : ℝ → ℝ} (hη : IsMollifier ε η) (v w : ℝ) :
    |mollAbs η v - mollAbs η w| ≤ |v - w| := by
  unfold mollAbs
  rw [← integral_sub (hη.integrable_abs_sub_mul v) (hη.integrable_abs_sub_mul w)]
  calc |∫ y, (|v - y| * η y - |w - y| * η y)|
      ≤ ∫ y, |(|v - y| * η y - |w - y| * η y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y, |v - w| * η y := by
        refine integral_mono
          ((hη.integrable_abs_sub_mul v).sub (hη.integrable_abs_sub_mul w)).abs
          (hη.integrable.const_mul _) fun y => ?_
        dsimp only
        rw [← sub_mul, abs_mul, abs_of_nonneg (hη.nonneg y)]
        refine mul_le_mul_of_nonneg_right ?_ (hη.nonneg y)
        calc |(|v - y| - |w - y|)| ≤ |v - y - (w - y)| := abs_abs_sub_abs_le_abs_sub _ _
          _ = |v - w| := by rw [sub_sub_sub_cancel_right]
    _ = |v - w| := by rw [integral_const_mul, hη.integral_eq_one, mul_one]

/-- `mollAbs η` is convex on `ℝ`: each `v ↦ |v - y|` is convex, and integration against the
nonnegative weight `η` preserves convex combinations. -/
theorem convexOn_mollAbs {ε : ℝ} {η : ℝ → ℝ} (hη : IsMollifier ε η) :
    ConvexOn ℝ Set.univ (mollAbs η) := by
  refine ⟨convex_univ, fun v _ w _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  unfold mollAbs
  have hv := (hη.integrable_abs_sub_mul v).const_mul a
  have hw := (hη.integrable_abs_sub_mul w).const_mul b
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hv hw]
  refine integral_mono (hη.integrable_abs_sub_mul _) (hv.add hw) fun y => ?_
  dsimp only
  have h1 : |a * v + b * w - y| ≤ a * |v - y| + b * |w - y| := by
    calc |a * v + b * w - y| = |a * (v - y) + b * (w - y)| := by
          congr 1
          linear_combination y * hab
      _ ≤ |a * (v - y)| + |b * (w - y)| := abs_add_le _ _
      _ = a * |v - y| + b * |w - y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have := mul_le_mul_of_nonneg_right h1 (hη.nonneg y)
  nlinarith

/-! ### The smooth maximum -/

/-- The page's maximum `M_ε(a, b) = (a + b + m_ε(a - b)) / 2`, with `m_ε = mollAbs η`. Since
`max a b = (a + b + |a - b|) / 2`, it replaces `|·|` by its mollification. -/
noncomputable def smoothMax (η : ℝ → ℝ) (a b : ℝ) : ℝ := (a + b + mollAbs η (a - b)) / 2

/-- `max a b ≤ smoothMax η a b`, from `|a - b| ≤ mollAbs η (a - b)`. -/
theorem max_le_smoothMax {ε : ℝ} {η : ℝ → ℝ} (hη : IsMollifier ε η) (a b : ℝ) :
    max a b ≤ smoothMax η a b := by
  have h := abs_le_mollAbs hη (a - b)
  unfold smoothMax
  refine max_le ?_ ?_ <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]

/-- `smoothMax η a b = max a b` when the inputs are at least `ε` apart, by `mollAbs_eq_abs`. -/
theorem smoothMax_eq_max {ε : ℝ} {η : ℝ → ℝ} (hη : IsMollifier ε η) {a b : ℝ}
    (hab : ε ≤ |a - b|) : smoothMax η a b = max a b := by
  unfold smoothMax
  rw [mollAbs_eq_abs hη hab]
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- `smoothMax η` is nondecreasing in its first argument. If `a ≤ a'`, the `1`-Lipschitz bound
gives `mollAbs η (a - b) - mollAbs η (a' - b) ≤ a' - a`. -/
theorem smoothMax_mono_left {ε : ℝ} {η : ℝ → ℝ} (hη : IsMollifier ε η) {a a' : ℝ}
    (h : a ≤ a') (b : ℝ) : smoothMax η a b ≤ smoothMax η a' b := by
  have hl := abs_mollAbs_sub_le hη (a - b) (a' - b)
  rw [sub_sub_sub_cancel_right, abs_sub_comm a a', abs_of_nonneg (sub_nonneg.mpr h)] at hl
  unfold smoothMax
  linarith [le_abs_self (mollAbs η (a - b) - mollAbs η (a' - b))]

/-- `smoothMax η` is nondecreasing in its second argument. If `b ≤ b'`, the `1`-Lipschitz bound
gives `mollAbs η (a - b) - mollAbs η (a - b') ≤ b' - b`. -/
theorem smoothMax_mono_right {ε : ℝ} {η : ℝ → ℝ} (hη : IsMollifier ε η) (a : ℝ) {b b' : ℝ}
    (h : b ≤ b') : smoothMax η a b ≤ smoothMax η a b' := by
  have hl := abs_mollAbs_sub_le hη (a - b) (a - b')
  rw [sub_sub_sub_cancel_left, abs_of_nonneg (sub_nonneg.mpr h)] at hl
  unfold smoothMax
  linarith [le_abs_self (mollAbs η (a - b) - mollAbs η (a - b'))]

/-- `smoothMax η` is jointly convex: for `s, t ≥ 0` with `s + t = 1`,
`smoothMax η (s p + t p') (s q + t q') ≤ s smoothMax η p q + t smoothMax η p' q'`. This is the
convexity of `mollAbs η` at `s (p - q) + t (p' - q')`. -/
theorem smoothMax_combo_le {ε : ℝ} {η : ℝ → ℝ} (hη : IsMollifier ε η) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hst : s + t = 1) (p q p' q' : ℝ) :
    smoothMax η (s * p + t * p') (s * q + t * q') ≤
      s * smoothMax η p q + t * smoothMax η p' q' := by
  have hc := (convexOn_mollAbs hη).2 (Set.mem_univ (p - q)) (Set.mem_univ (p' - q')) hs ht hst
  simp only [smul_eq_mul] at hc
  unfold smoothMax
  have e : s * p + t * p' - (s * q + t * q') = s * (p - q) + t * (p' - q') := by ring
  rw [e]
  nlinarith

/-- The smooth maximum preserves convexity: if `f` and `g` are convex on `s`, so is
`x ↦ smoothMax η (f x) (g x)`. We bound `f` and `g` at a convex combination, use that
`smoothMax η` is nondecreasing in each argument, and then use its joint convexity. -/
theorem convexOn_smoothMax_comp {ε : ℝ} {η : ℝ → ℝ} (hη : IsMollifier ε η)
    {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E} {f g : E → ℝ}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ s g) :
    ConvexOn ℝ s (fun x => smoothMax η (f x) (g x)) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h1 := hf.2 hx hy ha hb hab
  have h2 := hg.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 h2
  calc smoothMax η (f (a • x + b • y)) (g (a • x + b • y))
      ≤ smoothMax η (a * f x + b * f y) (g (a • x + b • y)) := smoothMax_mono_left hη h1 _
    _ ≤ smoothMax η (a * f x + b * f y) (a * g x + b * g y) := smoothMax_mono_right hη _ h2
    _ ≤ a * smoothMax η (f x) (g x) + b * smoothMax η (f y) (g y) :=
        smoothMax_combo_le hη ha hb hab _ _ _ _

/-! ### Radial Hessian entries -/

/-- For `v = cosh r` on the disk with metric `dr² + b² dφ²`, the page's radial and angular
Hessian entries are `cosh r` and `sinh r * b' / b`. If `0 ≤ r`, `0 ≤ b` and `0 ≤ b'`, the first is
positive and the second is nonnegative. Only these signs are proved here, not the Hessian
formula. -/
theorem radial_hessian_entries_nonneg {r b b' : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (hb' : 0 ≤ b') :
    0 < Real.cosh r ∧ 0 ≤ Real.sinh r * b' / b :=
  ⟨Real.cosh_pos r, div_nonneg (mul_nonneg (Real.sinh_nonneg_iff.mpr hr) hb') hb⟩

end RicciFlow.Analysis.ConvexSmoothMaximum
