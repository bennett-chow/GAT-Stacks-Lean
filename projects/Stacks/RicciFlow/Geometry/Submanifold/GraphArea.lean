/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The area of a graph `t f` over a fixed domain

Over the unit disk `D` take the graph of `t f`, where `f` is smooth and vanishes on the rim.
The coordinate tangents `(1, 0, t f_x)` and `(0, 1, t f_y)` have cross product
`(-t f_x, -t f_y, 1)`, of length `√(1 + t² |∇f|²)`. Hence the area is

  `A(t) = ∫_D √(1 + t² |∇f|²) dx dy`.

We prove the two statements of the source about this function:

* `area_le_graphArea` : `A(0) ≤ A(t)` for every `t` (every such graph has area at least
  that of the flat disk);
* `hasDerivAt_graphArea_zero` : `A'(0) = 0` (the flat disk is stationary).

**Setting.** Write `g = |∇f|²`. We only use that `g ≥ 0` and `g` is integrable for a finite
measure `μ`. For smooth `f` on the closed unit disk, `g` is continuous and bounded, so both
hold for `μ` = Lebesgue measure on `D`. Nothing about the rim condition is used here: it
matters for other competitors, not for this family.

**Why.** For `y ≥ 0` and `s = t² ≥ 0`,

  `1 ≤ √(1 + s y) ≤ 1 + s y / 2`,

the upper bound because `(1 + s y / 2)² = 1 + s y + s² y² / 4`. Integrating,
`0 ≤ A(t) - A(0) ≤ (t² / 2) ∫ g dμ`. The left inequality is the area comparison. The right
one says `A(t) - A(0) = O(t²)`, so the difference quotient tends to `0`. This replaces the
source's appeal to smoothness and evenness of the integrand: it needs no differentiation under
the integral sign.
-/

namespace RicciFlow.Geometry.Submanifold

open MeasureTheory Filter Asymptotics Topology

variable {α : Type*} [MeasurableSpace α]

/-- Lower pointwise bound `1 ≤ √(1 + s y)` for `s, y ≥ 0`. -/
lemma one_le_sqrt_one_add_mul {s y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) :
    1 ≤ Real.sqrt (1 + s * y) := by
  rw [Real.one_le_sqrt]
  nlinarith [mul_nonneg hs hy]

/-- Upper pointwise bound `√(1 + s y) ≤ 1 + s y / 2` for `s, y ≥ 0`. -/
lemma sqrt_one_add_mul_le {s y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) :
    Real.sqrt (1 + s * y) ≤ 1 + s * y / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · nlinarith [mul_nonneg hs hy]
  · nlinarith [sq_nonneg (s * y), mul_nonneg hs hy]

/-- The area integrand `√(1 + t² g)` is integrable for a finite measure. -/
lemma integrable_sqrt_one_add_sq_mul (μ : Measure α) [IsFiniteMeasure μ] {g : α → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg : Integrable g μ) (t : ℝ) :
    Integrable (fun x => Real.sqrt (1 + t ^ 2 * g x)) μ := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add (hg.const_mul (t ^ 2 / 2))) ?_ ?_
  · exact Real.continuous_sqrt.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add (hg.aestronglyMeasurable.const_mul _))
  · refine Eventually.of_forall fun x => ?_
    have h1 := one_le_sqrt_one_add_mul (sq_nonneg t) (hg0 x)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have h2 := sqrt_one_add_mul_le (sq_nonneg t) (hg0 x)
    simp only [Pi.add_apply]
    linarith

/-- The area excess `A(t) - A(0)` lies between `0` and `(t² / 2) ∫ g dμ`. -/
lemma graphArea_sub_bounds (μ : Measure α) [IsFiniteMeasure μ] {g : α → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg : Integrable g μ) (t : ℝ) :
    0 ≤ (∫ x, Real.sqrt (1 + t ^ 2 * g x) ∂μ) - ∫ x, Real.sqrt (1 + 0 ^ 2 * g x) ∂μ ∧
      (∫ x, Real.sqrt (1 + t ^ 2 * g x) ∂μ) - ∫ x, Real.sqrt (1 + 0 ^ 2 * g x) ∂μ ≤
        t ^ 2 / 2 * ∫ x, g x ∂μ := by
  have ht := integrable_sqrt_one_add_sq_mul μ hg0 hg t
  have h0 := integrable_sqrt_one_add_sq_mul μ hg0 hg 0
  rw [← integral_sub ht h0, ← integral_const_mul]
  constructor
  · refine integral_nonneg fun x => ?_
    have := one_le_sqrt_one_add_mul (sq_nonneg t) (hg0 x)
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, add_zero, Real.sqrt_one]
    linarith
  · refine integral_mono (ht.sub h0) (hg.const_mul _) fun x => ?_
    have := sqrt_one_add_mul_le (sq_nonneg t) (hg0 x)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
      Real.sqrt_one]
    linarith

/-- **Every graph `t f` has area at least that of the flat disk:** `A(0) ≤ A(t)`. -/
theorem area_le_graphArea (μ : Measure α) [IsFiniteMeasure μ] {g : α → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg : Integrable g μ) (t : ℝ) :
    ∫ x, Real.sqrt (1 + 0 ^ 2 * g x) ∂μ ≤ ∫ x, Real.sqrt (1 + t ^ 2 * g x) ∂μ := by
  linarith [(graphArea_sub_bounds μ hg0 hg t).1]

/-- **The flat disk is stationary:** `A'(0) = 0`, since `0 ≤ A(t) - A(0) ≤ (t²/2) ∫ g`. -/
theorem hasDerivAt_graphArea_zero (μ : Measure α) [IsFiniteMeasure μ] {g : α → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg : Integrable g μ) :
    HasDerivAt (fun t : ℝ => ∫ x, Real.sqrt (1 + t ^ 2 * g x) ∂μ) 0 0 := by
  rw [hasDerivAt_iff_isLittleO]
  simp only [sub_zero, smul_zero]
  have hO : (fun t : ℝ => (∫ x, Real.sqrt (1 + t ^ 2 * g x) ∂μ) -
      ∫ x, Real.sqrt (1 + 0 ^ 2 * g x) ∂μ) =O[𝓝 0] fun t : ℝ => t ^ 2 := by
    refine IsBigO.of_bound ((∫ x, g x ∂μ) / 2) (Eventually.of_forall fun t => ?_)
    obtain ⟨h1, h2⟩ := graphArea_sub_bounds μ hg0 hg t
    rw [Real.norm_eq_abs, abs_of_nonneg h1, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
    linarith
  exact hO.trans_isLittleO (isLittleO_pow_id one_lt_two)

end RicciFlow.Geometry.Submanifold
