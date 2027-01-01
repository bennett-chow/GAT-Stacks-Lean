/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Flat-norm bounds for two antiparallel unit segments

This file checks the explicit calculations on the page "From weak to flat convergence"
(Chapter 7, §15), `geometric-measure-theory/flat-limit.html`. No currents are defined here.

The example is the current `T` made of two horizontal unit segments over `0 ≤ x ≤ 1`, at
heights `g / 2` and `-g / 2` for a gap `g > 0`, the upper one oriented to the right and the
lower one to the left. Its mass is `2`. The page bounds its integral flat norm `𝓕(T)` from both
sides. The inequalities between `𝓕(T)` and the numbers below are the page's argument and are
not proved here; this file proves the arithmetic, calculus and integrals used in them.

* Strips (fold-out `#signs`, figure `#close-strips`). Cutting into four strips of width `1/4`,
  the two outside vertical edges have total length `2 g` and the four rectangles have total
  area `4 (g / 4) = g`, so the decomposition costs `3 g`; counting all eight vertical sides
  before cancellation gives `8 g + g = 9 g` (`signs_totals`).
* Bent ends (fold-out `#bend`). Replacing each vertical end by two sloping edges with the
  middle vertex moved inward by `b` removes area `b g` and replaces length `2 g` by
  `4 √((g/2)² + b²)`. For `g > 0` the extra length equals `4 b² / (√((g/2)² + b²) + g/2)`
  (`sloping_excess_eq`), hence is at most `4 b² / g` (`sloping_excess_le`). So the cost is at
  most `3 g − (b g − 4 b² / g)` (`bent_total_le_sub_saving`). The saving `b g − 4 b² / g`
  equals `g³/16 − (4/g)(b − g²/8)²` (`saving_eq_sub_sq`), has derivative `g − 8 b / g`
  (`hasDerivAt_saving`), vanishing exactly at `b = g²/8` (`saving_deriv_eq_zero_iff`), and
  is at most `g³/16` for every real `b` when `g > 0` (`saving_le`), with equality at
  `b = g²/8` (`saving_at_optimum`). This is the *guaranteed* saving `L(b) = b g − 4 b² / g`,
  a lower bound: since `√((g/2)² + b²) + g/2 > g` for `b ≠ 0`, the exact saving
  `S(b) = b g − 4 b² / (√((g/2)² + b²) + g/2)` is strictly larger than `L(b)`, so at
  `b = g²/8` the polygon saves strictly more than `g³/16`. The completed square maximizes `L`,
  not `S`. Reading the scalar cost bound as the cost of this simple polygon also needs the
  cuts to be disjoint. For `0 < g ≤ 1` the choice `b = g²/8` has `2 b < 1`
  (`two_mul_bend_lt_one`), and the cost is at most `3 g − g³/16` (`bent_total_le`).
* Lower bound (fold-out `#lower`). The test form `α = 3 y dx + (2 x − 1) dy` is recorded by
  its coefficient pair `alpha`. Its curl coefficient `∂ₓ(2x − 1) − ∂ᵧ(3y)` is `−1`
  (`curl_alpha`). The `dx`-coefficient integrates to `3 g / 2` along each oriented segment,
  `3 g` in total (`pairing_alpha`). On the box `0 ≤ x ≤ 1`, `|y| ≤ g / 2`, the squared
  pointwise norm `9 y² + (2x − 1)²` is at most `1 + 9 g²/4` (`alpha_normSq_le`). The scalar
  step of the test-form estimate: if `|3 g| ≤ F · max (√(1 + 9 g²/4)) 1` then
  `3 g / √(1 + 9 g²/4) ≤ F` (`test_lower_bound`). For `g ≥ 0` this lower value is at most
  the upper value `3 g` (`lower_le_upper`), and divided by `g` it tends to `3` as `g ↓ 0`
  (`tendsto_lower_div`).

The disk analogue is the subject of the related development
(`RicciFlow/MeasureTheory/CylinderFlatBounds.lean`), which this file does not import.
-/

namespace RicciFlow.MeasureTheory.SegmentFlatBounds

open Filter Topology

/-! ### Strips -/

/-- Strip costs for the gap `g` (fold-out `#signs`). After cancellation the two outside vertical
edges have total length `2 g` and the four rectangles of width `1/4` and height `g` have total
area `4 (g / 4)`; the sum is `3 g`. Counting all eight vertical sides (length `8 g`) plus the
area `g` gives `9 g`. Both identities hold for every real `g`. -/
theorem signs_totals (g : ℝ) : 2 * g + 4 * (g / 4) = 3 * g ∧ 8 * g + g = 9 * g :=
  ⟨by ring, by ring⟩

/-! ### Bent ends -/

/-- For `0 < g ≤ 1` the inward displacement `b = g² / 8` satisfies `2 b < 1`, so the two
triangular cuts (one at each end of the unit-length strip) do not meet (fold-out `#bend`).
Both hypotheses are used: `g ≤ 1` with `g > 0` gives `g² ≤ 1`. -/
theorem two_mul_bend_lt_one {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) : 2 * (g ^ 2 / 8) < 1 := by
  have : g ^ 2 ≤ 1 := by nlinarith
  linarith

/-- Rationalized extra length of the bent ends (fold-out `#bend`). The four sloping edges have
total length `4 √((g/2)² + b²)`; subtracting the old vertical length `2 g` leaves
`4 b² / (√((g/2)² + b²) + g/2)`. Here `g > 0` keeps the denominator positive; `b` is any real. -/
theorem sloping_excess_eq {g : ℝ} (hg : 0 < g) (b : ℝ) :
    4 * √((g / 2) ^ 2 + b ^ 2) - 2 * g = 4 * b ^ 2 / (√((g / 2) ^ 2 + b ^ 2) + g / 2) := by
  have hs : √((g / 2) ^ 2 + b ^ 2) ^ 2 = (g / 2) ^ 2 + b ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hpos : 0 < √((g / 2) ^ 2 + b ^ 2) + g / 2 := by positivity
  rw [eq_div_iff hpos.ne']
  linear_combination 4 * hs

/-- The extra length of the bent ends is at most `4 b² / g` when `g > 0` (fold-out `#bend`),
because the denominator `√((g/2)² + b²) + g/2` is at least `g`. -/
theorem sloping_excess_le {g : ℝ} (hg : 0 < g) (b : ℝ) :
    4 * √((g / 2) ^ 2 + b ^ 2) - 2 * g ≤ 4 * b ^ 2 / g := by
  rw [sloping_excess_eq hg b]
  have hroot : g / 2 ≤ √((g / 2) ^ 2 + b ^ 2) :=
    (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith [sq_nonneg b])
  exact div_le_div_of_nonneg_left (by positivity) hg (by linarith)

/-- The lower bound `b g − 4 b² / g` for the saving, written as a completed square: it equals
`g³/16 − (4/g)(b − g²/8)²` for every real `b` and every `g ≠ 0` (fold-out `#bend`). -/
theorem saving_eq_sub_sq {g : ℝ} (hg : g ≠ 0) (b : ℝ) :
    b * g - 4 * b ^ 2 / g = g ^ 3 / 16 - 4 / g * (b - g ^ 2 / 8) ^ 2 := by
  field_simp
  ring

/-- At `b = g²/8` the removed area is `b g = g³/8`, the extra length bound is
`4 b² / g = g³/16`, and the guaranteed saving `b g − 4 b² / g` is `g³/16`, its maximum
(fold-out `#bend`); `g ≠ 0` is needed to cancel. The exact saving of the bent polygon at
this `b` is strictly larger, since the extra length bound `4 b² / g` overestimates the true
excess. -/
theorem saving_at_optimum {g : ℝ} (hg : g ≠ 0) :
    g ^ 2 / 8 * g = g ^ 3 / 8 ∧ 4 * (g ^ 2 / 8) ^ 2 / g = g ^ 3 / 16 ∧
      g ^ 2 / 8 * g - 4 * (g ^ 2 / 8) ^ 2 / g = g ^ 3 / 16 := by
  refine ⟨by ring, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring

/-- The derivative in `b` of the saving bound `b g − 4 b² / g` is `g − 8 b / g`
(fold-out `#bend`). This holds for all real `g` and `b` with Lean's convention `x / 0 = 0`. -/
theorem hasDerivAt_saving (g b : ℝ) :
    HasDerivAt (fun b : ℝ => b * g - 4 * b ^ 2 / g) (g - 8 * b / g) b := by
  have h := HasDerivAt.sub (HasDerivAt.mul_const (hasDerivAt_id b) g)
    (HasDerivAt.div_const (HasDerivAt.const_mul 4 (hasDerivAt_pow 2 b)) g)
  convert h using 1
  · funext x
    simp only [Pi.sub_apply, id]
  · simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    ring

/-- For `g ≠ 0` the derivative `g − 8 b / g` of the saving bound vanishes exactly at
`b = g²/8` (fold-out `#bend`). -/
theorem saving_deriv_eq_zero_iff {g : ℝ} (hg : g ≠ 0) (b : ℝ) :
    g - 8 * b / g = 0 ↔ b = g ^ 2 / 8 := by
  rw [sub_eq_zero, eq_div_iff hg]
  constructor <;> intro h <;> nlinarith

/-- For `g > 0` the saving bound `b g − 4 b² / g` is at most `g³/16` for every real `b`, by the
completed square `saving_eq_sub_sq`; the subtracted term `(4/g)(b − g²/8)²` is nonnegative
because `g > 0` (fold-out `#bend`). -/
theorem saving_le {g : ℝ} (hg : 0 < g) (b : ℝ) : b * g - 4 * b ^ 2 / g ≤ g ^ 3 / 16 := by
  rw [saving_eq_sub_sq hg.ne' b]
  have : 0 ≤ 4 / g * (b - g ^ 2 / 8) ^ 2 := by positivity
  linarith

/-- Cost of the bent-end decomposition for a displacement `b` (fold-out `#bend`): the strip
cost `3 g` minus the removed area `b g`, plus the extra length `4 √((g/2)² + b²) − 2 g`, is at
most `3 g − (b g − 4 b² / g)`, using `sloping_excess_le` (which needs `g > 0`). -/
theorem bent_total_le_sub_saving {g : ℝ} (hg : 0 < g) (b : ℝ) :
    (3 * g - b * g) + (4 * √((g / 2) ^ 2 + b ^ 2) - 2 * g) ≤
      3 * g - (b * g - 4 * b ^ 2 / g) := by
  linarith [sloping_excess_le hg b]

/-- With `b = g²/8` and `g > 0` the bent-end decomposition costs at most `3 g − g³/16`
(fold-out `#bend`). The page also assumes `g ≤ 1`, which only serves `two_mul_bend_lt_one`
(the polygon is simple); this inequality does not need it. -/
theorem bent_total_le {g : ℝ} (hg : 0 < g) :
    (3 * g - g ^ 2 / 8 * g) + (4 * √((g / 2) ^ 2 + (g ^ 2 / 8) ^ 2) - 2 * g) ≤
      3 * g - g ^ 3 / 16 := by
  have h := bent_total_le_sub_saving hg (g ^ 2 / 8)
  rw [(saving_at_optimum hg.ne').2.2] at h
  exact h

/-! ### The test form -/

/-- Coefficients of the test form `α = 3 y dx + (2 x − 1) dy` on the plane (fold-out `#lower`):
the first entry is the `dx`-coefficient `3 y`, the second the `dy`-coefficient `2 x − 1`,
at the point `p = (x, y)`. -/
def alpha (p : ℝ × ℝ) : ℝ × ℝ := (3 * p.2, 2 * p.1 - 1)

/-- The `dy`-coefficient `2 x − 1` of `alpha` has `x`-derivative `2`. -/
theorem hasDerivAt_alpha_snd (x y : ℝ) : HasDerivAt (fun t : ℝ => (alpha (t, y)).2) 2 x := by
  simpa [alpha] using HasDerivAt.sub_const 1 (HasDerivAt.const_mul 2 (hasDerivAt_id x))

/-- The `dx`-coefficient `3 y` of `alpha` has `y`-derivative `3`. -/
theorem hasDerivAt_alpha_fst (x y : ℝ) : HasDerivAt (fun t : ℝ => (alpha (x, t)).1) 3 y := by
  simpa [alpha] using HasDerivAt.const_mul 3 (hasDerivAt_id y)

/-- Curl coefficient of `α` (fold-out `#lower`): `dα = (∂ₓ(2x − 1) − ∂ᵧ(3y)) dx ∧ dy` and the
coefficient is `2 − 3 = −1` at every point. -/
theorem curl_alpha (x y : ℝ) :
    deriv (fun t : ℝ => (alpha (t, y)).2) x - deriv (fun t : ℝ => (alpha (x, t)).1) y = -1 := by
  rw [(hasDerivAt_alpha_snd x y).deriv, (hasDerivAt_alpha_fst x y).deriv]
  norm_num

/-- Pairing of `α` with the two segments (fold-out `#lower`). On a horizontal segment only the
`dx`-coefficient contributes. The upper segment at height `g / 2`, run rightward, gives
`∫₀¹ 3 (g/2) dx = 3 g / 2`; the lower segment at height `−g / 2`, run leftward (factor `−1`),
also gives `3 g / 2`; the total is `3 g`. This holds for every real `g`. -/
theorem pairing_alpha (g : ℝ) :
    (∫ x in (0 : ℝ)..1, (alpha (x, g / 2)).1) = 3 * g / 2 ∧
      (∫ x in (0 : ℝ)..1, (alpha (x, -g / 2)).1) * (-1) = 3 * g / 2 ∧
      (∫ x in (0 : ℝ)..1, (alpha (x, g / 2)).1) +
        (∫ x in (0 : ℝ)..1, (alpha (x, -g / 2)).1) * (-1) = 3 * g := by
  have h (c : ℝ) : (∫ x in (0 : ℝ)..1, (alpha (x, c)).1) = 3 * c := by simp [alpha]
  refine ⟨?_, ?_, ?_⟩
  · rw [h]; ring
  · rw [h]; ring
  · rw [h, h]; ring

/-- Pointwise bound for `α` on the box `0 ≤ x ≤ 1`, `|y| ≤ g / 2` (fold-out `#lower`): the squared
Euclidean norm of the coefficient pair is `9 y² + (2x − 1)²`, and this is at most
`1 + 9 g²/4`. The bounds on `x` give `(2x − 1)² ≤ 1`; the bound on `|y|` gives `9 y² ≤ 9 g²/4`. -/
theorem alpha_normSq_le {g x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy : |y| ≤ g / 2) :
    (alpha (x, y)).1 ^ 2 + (alpha (x, y)).2 ^ 2 = 9 * y ^ 2 + (2 * x - 1) ^ 2 ∧
      9 * y ^ 2 + (2 * x - 1) ^ 2 ≤ 1 + 9 * g ^ 2 / 4 := by
  refine ⟨by simp only [alpha]; ring, ?_⟩
  have hy2 : y ^ 2 ≤ (g / 2) ^ 2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  nlinarith [mul_nonneg hx0 (sub_nonneg.2 hx1)]

/-- Scalar step of the test-form estimate (fold-out `#lower`). If the pairing `3 g` satisfies
`|3 g| ≤ F · max c₁ 1`, where `c₁ = √(1 + 9 g²/4)` bounds the comass of `α` on the box and `1`
that of `dα`, then `3 g / √(1 + 9 g²/4) ≤ F`. No sign condition on `g` or `F` is needed, since
`c₁ ≥ 1`. -/
theorem test_lower_bound {g F : ℝ} (hF : |3 * g| ≤ F * max (√(1 + 9 * g ^ 2 / 4)) 1) :
    3 * g / √(1 + 9 * g ^ 2 / 4) ≤ F := by
  have hc : 1 ≤ √(1 + 9 * g ^ 2 / 4) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg g])
  rw [max_eq_left hc] at hF
  rw [div_le_iff₀ (by linarith)]
  linarith [le_abs_self (3 * g)]

/-- For `g ≥ 0` the lower value `3 g / √(1 + 9 g²/4)` is at most the upper value `3 g`
(fold-out `#lower`), because the denominator is at least `1`. -/
theorem lower_le_upper {g : ℝ} (hg : 0 ≤ g) : 3 * g / √(1 + 9 * g ^ 2 / 4) ≤ 3 * g :=
  div_le_self (by positivity) (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg g]))

/-- Leading coefficient of the lower bound (fold-out `#lower`): `(3 g / √(1 + 9 g²/4)) / g`
tends to `3` as `g → 0` with `g > 0`. -/
theorem tendsto_lower_div :
    Tendsto (fun g : ℝ => 3 * g / √(1 + 9 * g ^ 2 / 4) / g) (𝓝[>] 0) (𝓝 3) := by
  have hcont : Continuous (fun g : ℝ => 3 / √(1 + 9 * g ^ 2 / 4)) :=
    continuous_const.div (by fun_prop) fun g => (Real.sqrt_pos.2 (by positivity)).ne'
  have h0 : Tendsto (fun g : ℝ => 3 / √(1 + 9 * g ^ 2 / 4)) (𝓝 0) (𝓝 3) := by
    simpa using hcont.tendsto 0
  refine (tendsto_nhdsWithin_of_tendsto_nhds h0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  have hg' : g ≠ 0 := ne_of_gt hg
  field_simp

end RicciFlow.MeasureTheory.SegmentFlatBounds
