/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Explicit steps of the two heat tests on the circle

Source: geometric-analysis/harmonic-maps/ripples.html ("Sharp initial estimates and infinite
travel near time zero", group "Two tests on the circle"). We formalize only the finite, explicit
steps of its two examples; the heat flow itself does not appear in the Lean.

Throughout `0 < α` (and `α < 1` where a statement says so), `q = 2 ^ (-α)` (a real power,
so `0 < q < 1`) and `c = (1 - q) / 2`.

**First test (item `#waves`).** The datum is
`f x = c * ∑ₖ qᵏ (1 - cos (2ᵏ x))`. We prove that the weights are summable with
`2 c ∑ₖ qᵏ = 1`, so `0 ≤ f ≤ 1` and `f 0 = 0` (`datum_normalization`, `datum_bounds`).
For the Hölder estimate at distance `d` the page splits at the last `j` with `2ʲ d ≤ 1`.
We prove: each term difference is at most `2^((1-α)k) |x - y|` and at most `2 qᵏ`
(`term_difference_bounds`); the low sum `∑_{k ≤ j} 2^((1-α)k)` is at most its last term divided
by `1 - 2^(α-1)` when `α < 1` (`low_geom_sum_le`); the tail is `∑_{k > j} qᵏ = q^(j+1)/(1-q)`
(`tail_geom_sum_eq`); the split scale gives `d 2^((1-α)j) ≤ d^α` and `q^(j+1) ≤ d^α`
(`split_scale_bounds`); together `c d ∑_{k ≤ j} 2^((1-α)k) + 2 c ∑_{k > j} qᵏ ≤ C_α d^α` with
`C_α = c (1 / (1 - 2^(α-1)) + 2 / (1 - q))` (`split_bound`). That this sum bounds
`|f x - f y|` (splitting the series of differences) is not proved here.

At time `t` the solution at `x = 0` is `u(t,0) = c ∑ₖ qᵏ (1 - e^(-4ᵏ t))`, and its termwise
time derivative is `c ∑ₖ qᵏ 4ᵏ e^(-4ᵏ t)`. We take these series as given (that they are the
heat solution and its derivative is not proved here) and prove: for `1 ≤ 4ʲ t < 4`,
`e^(-1) ≥ e^(-4ʲ t) > e^(-4)` (`exp_single_term_bounds`); both series are summable and are at
least their `j`-th terms, `c qʲ (1 - e^(-1))` and `c 2^((2-α)j) e^(-4)`
(`value_lower_bound`, `time_derivative_lower_bound`); and `√t / 2 < 2^(-j) ≤ √t`
(`scale_relation`), which turns these into the orders `t^(α/2)` and `t^(α/2-1)`.
For the gradient (the collapsible block headed `#gradient` inside `#waves`) we prove the
orthogonality `(1/π) ∫₀^{2π} sin(2ᵏ x) sin(2ʲ x) dx = [k = j]` (`sin_projection`); the
projection of the series `u_x` itself is not proved here.

**Second test (items `#travel`, `#average`, `#estimate`).** With `rₙ = e^(-n²)` the strips
`rₙ/n² ≤ |x| ≤ n rₙ` are disjoint because `(n+1) n² e^(-(2n+1)) < 1`; we prove this and the
equivalent `(n+1) r_(n+1) < rₙ / n²` for every `n ≥ 1` (the page uses `n ≥ 3`)
(`strip_spacing`). The Gaussian normalization `∫ e^(-z²/4) dz = √(4π)` of the block `#average`
is `gaussian_normalization`. For the final count in `#estimate`: if values `vₙ` (the page's
`u(tₙ, 0)`) satisfy `|vₙ - (-1)ⁿ/n| ≤ 1/(2n)` for `n ≥ 3`, then the sum of consecutive jumps
`∑ |v_(n+1) - vₙ|` diverges (`heights_variation_diverges`); the bound on `vₙ` itself, and the
passage from jumps to `∫ |u_t(t,0)| dt = ∞`, are not proved here. Finally the substitution
`t = r²` of the Dini comparison at the end of `#travel`, on `[ε, 1]` with `ε > 0`, is
`dini_substitution`.
-/

namespace RicciFlow.Analysis.LacunaryHeatRipples

/-! ### The weights `q = 2 ^ (-α)` -/

/-- The ratio `q = 2 ^ (-α)` (a real power) is positive. -/
theorem two_rpow_neg_pos (α : ℝ) : 0 < (2 : ℝ) ^ (-α) :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- For `α > 0` the ratio `q = 2 ^ (-α)` is less than one. -/
theorem two_rpow_neg_lt_one {α : ℝ} (hα : 0 < α) : (2 : ℝ) ^ (-α) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

/-- A real power of two with exponent `s * k`, `k` a natural number, is the `k`-th power of
`2 ^ s`. -/
theorem two_rpow_mul_natCast (s : ℝ) (k : ℕ) :
    (2 : ℝ) ^ (s * (k : ℝ)) = ((2 : ℝ) ^ s) ^ k := by
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]

/-- The weight of the `k`-th spatial derivative: `2 ^ ((1 - α) k) = qᵏ 2ᵏ`. -/
theorem two_rpow_one_sub_mul (α : ℝ) (k : ℕ) :
    (2 : ℝ) ^ ((1 - α) * (k : ℝ)) = ((2 : ℝ) ^ (-α)) ^ k * (2 : ℝ) ^ k := by
  rw [two_rpow_mul_natCast, show 1 - α = -α + 1 by ring, Real.rpow_add (by norm_num),
    Real.rpow_one, mul_pow]

/-- The weight of the `k`-th time derivative: `2 ^ ((2 - α) k) = qᵏ 4ᵏ`. -/
theorem two_rpow_two_sub_mul (α : ℝ) (k : ℕ) :
    (2 : ℝ) ^ ((2 - α) * (k : ℝ)) = ((2 : ℝ) ^ (-α)) ^ k * (4 : ℝ) ^ k := by
  rw [two_rpow_mul_natCast, show 2 - α = -α + 2 by ring, Real.rpow_add (by norm_num),
    Real.rpow_two, mul_pow]
  norm_num

/-! ### The datum (item `#waves`) -/

/-- **Normalization of the datum.** For `α > 0` put `q = 2 ^ (-α)` and `c = (1 - q) / 2`.
The weights `qᵏ` are summable and `2 c ∑ₖ qᵏ = 1`. This is why `f ≤ 1`: each bracket
`1 - cos (2ᵏ x)` is at most `2`. Only `α > 0` is used (it gives `q < 1`). -/
theorem datum_normalization (α : ℝ) (hα : 0 < α) :
    Summable (fun k : ℕ => ((2 : ℝ) ^ (-α)) ^ k) ∧
      2 * ((1 - (2 : ℝ) ^ (-α)) / 2) * (∑' k : ℕ, ((2 : ℝ) ^ (-α)) ^ k) = 1 := by
  have h0 := two_rpow_neg_pos α
  have h1 := two_rpow_neg_lt_one hα
  have hne : 1 - (2 : ℝ) ^ (-α) ≠ 0 := (sub_pos.mpr h1).ne'
  refine ⟨summable_geometric_of_lt_one h0.le h1, ?_⟩
  rw [tsum_geometric_of_lt_one h0.le h1]
  field_simp

/-- **The datum is between `0` and `1`.** For `α > 0`, `q = 2 ^ (-α)`, `c = (1 - q) / 2` and
every real `x`, the series `∑ₖ qᵏ (1 - cos (2ᵏ x))` converges (its terms lie in `[0, 2 qᵏ]`),
`f x = c ∑ₖ qᵏ (1 - cos (2ᵏ x))` satisfies `0 ≤ f x ≤ 1`, and `f 0 = 0`. The upper bound is
`datum_normalization`. -/
theorem datum_bounds (α : ℝ) (hα : 0 < α) (x : ℝ) :
    Summable (fun k : ℕ => ((2 : ℝ) ^ (-α)) ^ k * (1 - Real.cos ((2 : ℝ) ^ k * x))) ∧
      0 ≤ (1 - (2 : ℝ) ^ (-α)) / 2 *
        (∑' k : ℕ, ((2 : ℝ) ^ (-α)) ^ k * (1 - Real.cos ((2 : ℝ) ^ k * x))) ∧
      (1 - (2 : ℝ) ^ (-α)) / 2 *
        (∑' k : ℕ, ((2 : ℝ) ^ (-α)) ^ k * (1 - Real.cos ((2 : ℝ) ^ k * x))) ≤ 1 ∧
      (1 - (2 : ℝ) ^ (-α)) / 2 *
        (∑' k : ℕ, ((2 : ℝ) ^ (-α)) ^ k * (1 - Real.cos ((2 : ℝ) ^ k * 0))) = 0 := by
  have h0 := two_rpow_neg_pos α
  have h1 := two_rpow_neg_lt_one hα
  have hc : 0 ≤ (1 - (2 : ℝ) ^ (-α)) / 2 := by linarith
  have hg := summable_geometric_of_lt_one h0.le h1
  have hterm : ∀ k : ℕ, 0 ≤ ((2 : ℝ) ^ (-α)) ^ k * (1 - Real.cos ((2 : ℝ) ^ k * x)) :=
    fun k => mul_nonneg (pow_nonneg h0.le k) (by linarith [Real.cos_le_one ((2 : ℝ) ^ k * x)])
  have hle : ∀ k : ℕ, ((2 : ℝ) ^ (-α)) ^ k * (1 - Real.cos ((2 : ℝ) ^ k * x)) ≤
      2 * ((2 : ℝ) ^ (-α)) ^ k := by
    intro k
    have := Real.neg_one_le_cos ((2 : ℝ) ^ k * x)
    have := pow_nonneg h0.le k
    nlinarith
  have hs := Summable.of_nonneg_of_le hterm hle (hg.mul_left 2)
  refine ⟨hs, mul_nonneg hc (tsum_nonneg hterm), ?_, by simp⟩
  calc (1 - (2 : ℝ) ^ (-α)) / 2 *
        (∑' k : ℕ, ((2 : ℝ) ^ (-α)) ^ k * (1 - Real.cos ((2 : ℝ) ^ k * x)))
      ≤ (1 - (2 : ℝ) ^ (-α)) / 2 * (∑' k : ℕ, 2 * ((2 : ℝ) ^ (-α)) ^ k) :=
        mul_le_mul_of_nonneg_left (hs.tsum_le_tsum hle (hg.mul_left 2)) hc
    _ = 2 * ((1 - (2 : ℝ) ^ (-α)) / 2) * (∑' k : ℕ, ((2 : ℝ) ^ (-α)) ^ k) := by
        rw [tsum_mul_left]; ring
    _ = 1 := (datum_normalization α hα).2

/-! ### The geometric split (item `#waves`, "To estimate a difference") -/

/-- **The low sum costs a constant times its last term.** For `α < 1` the ratio
`ρ = 2 ^ (1 - α)` exceeds one, and
`∑_{k=0}^{j} 2 ^ ((1 - α) k) ≤ 2 ^ ((1 - α) j) / (1 - 2 ^ (α - 1))`.
The constant `1 / (1 - 1/ρ)` blows up as `α → 1`. -/
theorem low_geom_sum_le (α : ℝ) (hα1 : α < 1) (j : ℕ) :
    (∑ k ∈ Finset.range (j + 1), (2 : ℝ) ^ ((1 - α) * (k : ℝ))) ≤
      (2 : ℝ) ^ ((1 - α) * (j : ℝ)) / (1 - (2 : ℝ) ^ (α - 1)) := by
  have hρ : 1 < (2 : ℝ) ^ (1 - α) := Real.one_lt_rpow (by norm_num) (by linarith)
  have hρ0 : 0 < (2 : ℝ) ^ (1 - α) := by linarith
  have hinv : (2 : ℝ) ^ (α - 1) = ((2 : ℝ) ^ (1 - α))⁻¹ := by
    rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg (by norm_num)]
  have hd : 1 - ((2 : ℝ) ^ (1 - α))⁻¹ = ((2 : ℝ) ^ (1 - α) - 1) / (2 : ℝ) ^ (1 - α) := by
    field_simp
  simp only [two_rpow_mul_natCast]
  rw [hinv, hd, div_div_eq_mul_div, ← pow_succ, geom_sum_eq hρ.ne']
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- **The tail costs a constant times its first term.** For `α > 0` and `q = 2 ^ (-α)`,
`∑_{k > j} qᵏ = q^(j+1) / (1 - q)`. -/
theorem tail_geom_sum_eq (α : ℝ) (hα : 0 < α) (j : ℕ) :
    (∑' k : ℕ, ((2 : ℝ) ^ (-α)) ^ (k + j + 1)) =
      ((2 : ℝ) ^ (-α)) ^ (j + 1) / (1 - (2 : ℝ) ^ (-α)) := by
  have h0 := two_rpow_neg_pos α
  have h1 := two_rpow_neg_lt_one hα
  rw [show (fun k : ℕ => ((2 : ℝ) ^ (-α)) ^ (k + j + 1)) =
      fun k : ℕ => ((2 : ℝ) ^ (-α)) ^ (j + 1) * ((2 : ℝ) ^ (-α)) ^ k from
    funext fun k => by ring, tsum_mul_left, tsum_geometric_of_lt_one h0.le h1, div_eq_mul_inv]

/-- **The split scale.** For `0 < α < 1`, `d > 0` and `j` with `2ʲ d ≤ 1 < 2^(j+1) d`:
`d 2 ^ ((1 - α) j) ≤ d ^ α` (this uses `2ʲ d ≤ 1` and `α ≤ 1`) and
`q^(j+1) = (2^(-(j+1)))^α ≤ d ^ α` (this uses `2^(-(j+1)) < d` and `α ≥ 0`). -/
theorem split_scale_bounds (α d : ℝ) (j : ℕ) (hα : 0 < α) (hα1 : α < 1) (hd : 0 < d)
    (hj : (2 : ℝ) ^ j * d ≤ 1) (hj' : 1 < (2 : ℝ) ^ (j + 1) * d) :
    d * (2 : ℝ) ^ ((1 - α) * (j : ℝ)) ≤ d ^ α ∧ ((2 : ℝ) ^ (-α)) ^ (j + 1) ≤ d ^ α := by
  constructor
  · have e1 : (2 : ℝ) ^ ((1 - α) * (j : ℝ)) = ((2 : ℝ) ^ j) ^ (1 - α) := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have e2 : d = d ^ α * d ^ (1 - α) := by
      rw [← Real.rpow_add hd]; simp
    calc d * (2 : ℝ) ^ ((1 - α) * (j : ℝ)) = d ^ α * (((2 : ℝ) ^ j * d) ^ (1 - α)) := by
          rw [e1, Real.mul_rpow (by positivity) hd.le]
          nth_rewrite 1 [e2]
          ring
      _ ≤ d ^ α * 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_one (by positivity) hj (by linarith))
            (Real.rpow_nonneg hd.le _)
      _ = d ^ α := mul_one _
  · have hp : (0 : ℝ) < 2 ^ (j + 1) := by positivity
    have hinv : ((2 : ℝ) ^ (j + 1))⁻¹ ≤ d := by
      have := mul_le_mul_of_nonneg_left hj'.le (inv_nonneg.mpr hp.le)
      rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul] at this
    have e : ((2 : ℝ) ^ (-α)) ^ (j + 1) = (((2 : ℝ) ^ (j + 1))⁻¹) ^ α := by
      rw [Real.inv_rpow hp.le, ← Real.rpow_natCast 2 (j + 1), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) (j + 1), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_neg (by norm_num)]
      congr 1
      ring
    rw [e]
    exact Real.rpow_le_rpow (inv_nonneg.mpr hp.le) hinv hα.le

/-- **One term of a difference.** For every `α`, reals `x, y` and `k`, with `q = 2 ^ (-α)`:
`|qᵏ (1 - cos (2ᵏ x)) - qᵏ (1 - cos (2ᵏ y))|` is at most `2 ^ ((1 - α) k) |x - y|`
(cosine is `1`-Lipschitz, `Real.abs_cos_sub_cos_le`) and at most `2 qᵏ` (cosine lies in
`[-1, 1]`). The page uses the first bound for `k ≤ j` and the second for `k > j`. -/
theorem term_difference_bounds (α x y : ℝ) (k : ℕ) :
    |((2 : ℝ) ^ (-α)) ^ k * (1 - Real.cos ((2 : ℝ) ^ k * x)) -
        ((2 : ℝ) ^ (-α)) ^ k * (1 - Real.cos ((2 : ℝ) ^ k * y))| ≤
        (2 : ℝ) ^ ((1 - α) * (k : ℝ)) * |x - y| ∧
      |((2 : ℝ) ^ (-α)) ^ k * (1 - Real.cos ((2 : ℝ) ^ k * x)) -
        ((2 : ℝ) ^ (-α)) ^ k * (1 - Real.cos ((2 : ℝ) ^ k * y))| ≤
        2 * ((2 : ℝ) ^ (-α)) ^ k := by
  have hq : 0 ≤ ((2 : ℝ) ^ (-α)) ^ k := pow_nonneg (two_rpow_neg_pos α).le k
  have e : ((2 : ℝ) ^ (-α)) ^ k * (1 - Real.cos ((2 : ℝ) ^ k * x)) -
      ((2 : ℝ) ^ (-α)) ^ k * (1 - Real.cos ((2 : ℝ) ^ k * y)) =
      ((2 : ℝ) ^ (-α)) ^ k * (Real.cos ((2 : ℝ) ^ k * y) - Real.cos ((2 : ℝ) ^ k * x)) := by
    ring
  rw [e, abs_mul, abs_of_nonneg hq]
  have hc : |Real.cos ((2 : ℝ) ^ k * y) - Real.cos ((2 : ℝ) ^ k * x)| ≤ (2 : ℝ) ^ k * |x - y| :=
    calc _ ≤ |(2 : ℝ) ^ k * y - (2 : ℝ) ^ k * x| := Real.abs_cos_sub_cos_le _ _
      _ = (2 : ℝ) ^ k * |x - y| := by
          rw [← mul_sub, abs_mul, abs_of_pos (by positivity), abs_sub_comm]
  have h2 : |Real.cos ((2 : ℝ) ^ k * y) - Real.cos ((2 : ℝ) ^ k * x)| ≤ 2 :=
    abs_le.mpr ⟨by linarith [Real.neg_one_le_cos ((2 : ℝ) ^ k * y),
        Real.cos_le_one ((2 : ℝ) ^ k * x)],
      by linarith [Real.cos_le_one ((2 : ℝ) ^ k * y), Real.neg_one_le_cos ((2 : ℝ) ^ k * x)]⟩
  constructor
  · calc ((2 : ℝ) ^ (-α)) ^ k *
          |Real.cos ((2 : ℝ) ^ k * y) - Real.cos ((2 : ℝ) ^ k * x)|
        ≤ ((2 : ℝ) ^ (-α)) ^ k * ((2 : ℝ) ^ k * |x - y|) :=
          mul_le_mul_of_nonneg_left hc hq
      _ = (2 : ℝ) ^ ((1 - α) * (k : ℝ)) * |x - y| := by
          rw [two_rpow_one_sub_mul]; ring
  · calc ((2 : ℝ) ^ (-α)) ^ k *
          |Real.cos ((2 : ℝ) ^ k * y) - Real.cos ((2 : ℝ) ^ k * x)|
        ≤ ((2 : ℝ) ^ (-α)) ^ k * 2 := mul_le_mul_of_nonneg_left h2 hq
      _ = 2 * ((2 : ℝ) ^ (-α)) ^ k := mul_comm _ _

/-- **The two geometric sums give `C_α d^α`.** For `0 < α < 1`, `q = 2 ^ (-α)`,
`c = (1 - q) / 2`, `d > 0` and the split index `j` with `2ʲ d ≤ 1 < 2^(j+1) d`:
`c d ∑_{k ≤ j} 2 ^ ((1 - α) k) + 2 c ∑_{k > j} qᵏ ≤ c (1 / (1 - 2^(α-1)) + 2 / (1 - q)) d^α`.
The first sum is bounded by `low_geom_sum_le` and the first part of `split_scale_bounds`, the
second by `tail_geom_sum_eq` and the second part of `split_scale_bounds`. (That the left side
bounds `|f x - f y|` at `|x - y| = d` is not proved here.) -/
theorem split_bound (α d : ℝ) (j : ℕ) (hα : 0 < α) (hα1 : α < 1) (hd : 0 < d)
    (hj : (2 : ℝ) ^ j * d ≤ 1) (hj' : 1 < (2 : ℝ) ^ (j + 1) * d) :
    (1 - (2 : ℝ) ^ (-α)) / 2 * d *
          (∑ k ∈ Finset.range (j + 1), (2 : ℝ) ^ ((1 - α) * (k : ℝ))) +
        2 * ((1 - (2 : ℝ) ^ (-α)) / 2) * (∑' k : ℕ, ((2 : ℝ) ^ (-α)) ^ (k + j + 1)) ≤
      (1 - (2 : ℝ) ^ (-α)) / 2 *
        (1 / (1 - (2 : ℝ) ^ (α - 1)) + 2 / (1 - (2 : ℝ) ^ (-α))) * d ^ α := by
  have hq1 := two_rpow_neg_lt_one hα
  have hc : 0 ≤ (1 - (2 : ℝ) ^ (-α)) / 2 := by linarith
  have hp1 : (2 : ℝ) ^ (α - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨s1, s2⟩ := split_scale_bounds α d j hα hα1 hd hj hj'
  rw [tail_geom_sum_eq α hα j]
  have A : d * (∑ k ∈ Finset.range (j + 1), (2 : ℝ) ^ ((1 - α) * (k : ℝ))) ≤
      d ^ α / (1 - (2 : ℝ) ^ (α - 1)) :=
    calc d * (∑ k ∈ Finset.range (j + 1), (2 : ℝ) ^ ((1 - α) * (k : ℝ)))
        ≤ d * ((2 : ℝ) ^ ((1 - α) * (j : ℝ)) / (1 - (2 : ℝ) ^ (α - 1))) :=
          mul_le_mul_of_nonneg_left (low_geom_sum_le α hα1 j) hd.le
      _ = d * (2 : ℝ) ^ ((1 - α) * (j : ℝ)) / (1 - (2 : ℝ) ^ (α - 1)) := by ring
      _ ≤ d ^ α / (1 - (2 : ℝ) ^ (α - 1)) := div_le_div_of_nonneg_right s1 (by linarith)
  have B : ((2 : ℝ) ^ (-α)) ^ (j + 1) / (1 - (2 : ℝ) ^ (-α)) ≤ d ^ α / (1 - (2 : ℝ) ^ (-α)) :=
    div_le_div_of_nonneg_right s2 (by linarith)
  calc (1 - (2 : ℝ) ^ (-α)) / 2 * d *
          (∑ k ∈ Finset.range (j + 1), (2 : ℝ) ^ ((1 - α) * (k : ℝ))) +
        2 * ((1 - (2 : ℝ) ^ (-α)) / 2) *
          (((2 : ℝ) ^ (-α)) ^ (j + 1) / (1 - (2 : ℝ) ^ (-α)))
      = (1 - (2 : ℝ) ^ (-α)) / 2 *
            (d * (∑ k ∈ Finset.range (j + 1), (2 : ℝ) ^ ((1 - α) * (k : ℝ)))) +
          2 * ((1 - (2 : ℝ) ^ (-α)) / 2) *
            (((2 : ℝ) ^ (-α)) ^ (j + 1) / (1 - (2 : ℝ) ^ (-α))) := by ring
    _ ≤ (1 - (2 : ℝ) ^ (-α)) / 2 * (d ^ α / (1 - (2 : ℝ) ^ (α - 1))) +
          2 * ((1 - (2 : ℝ) ^ (-α)) / 2) * (d ^ α / (1 - (2 : ℝ) ^ (-α))) :=
        add_le_add (mul_le_mul_of_nonneg_left A hc)
          (mul_le_mul_of_nonneg_left B (by linarith))
    _ = (1 - (2 : ℝ) ^ (-α)) / 2 *
          (1 / (1 - (2 : ℝ) ^ (α - 1)) + 2 / (1 - (2 : ℝ) ^ (-α))) * d ^ α := by ring

/-! ### Single-term lower bounds at `x = 0` (item `#waves`) -/

/-- **The exponential at the chosen scale.** If `1 ≤ 4ʲ t < 4` then
`e^(-4) < e^(-4ʲ t) ≤ e^(-1)`. -/
theorem exp_single_term_bounds (t : ℝ) (j : ℕ) (hj : 1 ≤ (4 : ℝ) ^ j * t)
    (hj' : (4 : ℝ) ^ j * t < 4) :
    Real.exp (-((4 : ℝ) ^ j * t)) ≤ Real.exp (-1) ∧
      Real.exp (-4) < Real.exp (-((4 : ℝ) ^ j * t)) :=
  ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_lt_exp.mpr (by linarith)⟩

/-- `y e^(-y) ≤ 1` for every real `y`, since `y ≤ y + 1 ≤ e^y`. -/
theorem mul_exp_neg_le_one (y : ℝ) : y * Real.exp (-y) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp y] : y ≤ Real.exp y)
    (Real.exp_pos (-y)).le
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h

/-- **Lower bound for the value.** For `α > 0`, `q = 2 ^ (-α)`, `c = (1 - q) / 2` and
`1 ≤ 4ʲ t` (so `t > 0`): the series `∑ₖ qᵏ (1 - e^(-4ᵏ t))` (the page's `(u(t,0) - f(0)) / c`)
converges, its terms are nonnegative, and its `j`-th term gives
`c qʲ (1 - e^(-1)) ≤ c ∑ₖ qᵏ (1 - e^(-4ᵏ t))`. The upper restriction `4ʲ t < 4` is not
needed here. -/
theorem value_lower_bound (α t : ℝ) (j : ℕ) (hα : 0 < α) (hj : 1 ≤ (4 : ℝ) ^ j * t) :
    Summable (fun k : ℕ => ((2 : ℝ) ^ (-α)) ^ k * (1 - Real.exp (-((4 : ℝ) ^ k * t)))) ∧
      (1 - (2 : ℝ) ^ (-α)) / 2 * ((2 : ℝ) ^ (-α)) ^ j * (1 - Real.exp (-1)) ≤
        (1 - (2 : ℝ) ^ (-α)) / 2 *
          (∑' k : ℕ, ((2 : ℝ) ^ (-α)) ^ k * (1 - Real.exp (-((4 : ℝ) ^ k * t)))) := by
  have h0 := two_rpow_neg_pos α
  have h1 := two_rpow_neg_lt_one hα
  have hc : 0 ≤ (1 - (2 : ℝ) ^ (-α)) / 2 := by linarith
  have h4 : (0 : ℝ) < 4 ^ j := by positivity
  have ht : 0 < t := by nlinarith
  have hn : ∀ k : ℕ, 0 ≤ ((2 : ℝ) ^ (-α)) ^ k * (1 - Real.exp (-((4 : ℝ) ^ k * t))) := by
    intro k
    have : 0 ≤ (4 : ℝ) ^ k * t := by positivity
    exact mul_nonneg (pow_nonneg h0.le k)
      (by linarith [Real.exp_le_one_iff.mpr (by linarith : -((4 : ℝ) ^ k * t) ≤ 0)])
  have hle : ∀ k : ℕ, ((2 : ℝ) ^ (-α)) ^ k * (1 - Real.exp (-((4 : ℝ) ^ k * t))) ≤
      ((2 : ℝ) ^ (-α)) ^ k := fun k =>
    mul_le_of_le_one_right (pow_nonneg h0.le k)
      (by linarith [Real.exp_pos (-((4 : ℝ) ^ k * t))])
  have hs := Summable.of_nonneg_of_le hn hle (summable_geometric_of_lt_one h0.le h1)
  refine ⟨hs, ?_⟩
  calc (1 - (2 : ℝ) ^ (-α)) / 2 * ((2 : ℝ) ^ (-α)) ^ j * (1 - Real.exp (-1))
      = (1 - (2 : ℝ) ^ (-α)) / 2 * (((2 : ℝ) ^ (-α)) ^ j * (1 - Real.exp (-1))) :=
        mul_assoc _ _ _
    _ ≤ (1 - (2 : ℝ) ^ (-α)) / 2 *
          (((2 : ℝ) ^ (-α)) ^ j * (1 - Real.exp (-((4 : ℝ) ^ j * t)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (by linarith [Real.exp_le_exp.mpr (by linarith : -((4 : ℝ) ^ j * t) ≤ -1)])
          (pow_nonneg h0.le j)) hc
    _ ≤ (1 - (2 : ℝ) ^ (-α)) / 2 *
          (∑' k : ℕ, ((2 : ℝ) ^ (-α)) ^ k * (1 - Real.exp (-((4 : ℝ) ^ k * t)))) :=
        mul_le_mul_of_nonneg_left (hs.le_tsum j fun i _ => hn i) hc

/-- **Lower bound for the time derivative.** For `α > 0`, `q = 2 ^ (-α)`, `c = (1 - q) / 2`
and `1 ≤ 4ʲ t < 4`: the series `∑ₖ qᵏ 4ᵏ e^(-4ᵏ t)` (the termwise time derivative of the
value series, the page's `u_t(t,0) / c`) converges, since `4ᵏ e^(-4ᵏ t) ≤ 1 / t` (from
`y e^(-y) ≤ 1` and `t > 0`, which follows from `1 ≤ 4ʲ t`), and its `j`-th term gives
`c 2 ^ ((2 - α) j) e^(-4) ≤ c ∑ₖ qᵏ 4ᵏ e^(-4ᵏ t)` (this uses `4ʲ t < 4`). That this series is
the time derivative of the value series is not proved here. -/
theorem time_derivative_lower_bound (α t : ℝ) (j : ℕ) (hα : 0 < α)
    (hj : 1 ≤ (4 : ℝ) ^ j * t) (hj' : (4 : ℝ) ^ j * t < 4) :
    Summable
        (fun k : ℕ => ((2 : ℝ) ^ (-α)) ^ k * (4 : ℝ) ^ k * Real.exp (-((4 : ℝ) ^ k * t))) ∧
      (1 - (2 : ℝ) ^ (-α)) / 2 * (2 : ℝ) ^ ((2 - α) * (j : ℝ)) * Real.exp (-4) ≤
        (1 - (2 : ℝ) ^ (-α)) / 2 *
          (∑' k : ℕ, ((2 : ℝ) ^ (-α)) ^ k * (4 : ℝ) ^ k * Real.exp (-((4 : ℝ) ^ k * t))) := by
  have h0 := two_rpow_neg_pos α
  have h1 := two_rpow_neg_lt_one hα
  have hc : 0 ≤ (1 - (2 : ℝ) ^ (-α)) / 2 := by linarith
  have h4 : (0 : ℝ) < 4 ^ j := by positivity
  have ht : 0 < t := by nlinarith
  have hn : ∀ k : ℕ, 0 ≤ ((2 : ℝ) ^ (-α)) ^ k * (4 : ℝ) ^ k * Real.exp (-((4 : ℝ) ^ k * t)) :=
    fun k => by positivity
  have hk : ∀ k : ℕ, (4 : ℝ) ^ k * Real.exp (-((4 : ℝ) ^ k * t)) ≤ 1 / t := by
    intro k
    rw [le_div_iff₀ ht]
    calc (4 : ℝ) ^ k * Real.exp (-((4 : ℝ) ^ k * t)) * t
        = (4 : ℝ) ^ k * t * Real.exp (-((4 : ℝ) ^ k * t)) := by ring
      _ ≤ 1 := mul_exp_neg_le_one _
  have hle : ∀ k : ℕ, ((2 : ℝ) ^ (-α)) ^ k * (4 : ℝ) ^ k * Real.exp (-((4 : ℝ) ^ k * t)) ≤
      1 / t * ((2 : ℝ) ^ (-α)) ^ k := by
    intro k
    calc ((2 : ℝ) ^ (-α)) ^ k * (4 : ℝ) ^ k * Real.exp (-((4 : ℝ) ^ k * t))
        = ((2 : ℝ) ^ (-α)) ^ k * ((4 : ℝ) ^ k * Real.exp (-((4 : ℝ) ^ k * t))) :=
          mul_assoc _ _ _
      _ ≤ ((2 : ℝ) ^ (-α)) ^ k * (1 / t) := mul_le_mul_of_nonneg_left (hk k) (pow_nonneg h0.le k)
      _ = 1 / t * ((2 : ℝ) ^ (-α)) ^ k := mul_comm _ _
  have hs := Summable.of_nonneg_of_le hn hle
    ((summable_geometric_of_lt_one h0.le h1).mul_left (1 / t))
  refine ⟨hs, ?_⟩
  calc (1 - (2 : ℝ) ^ (-α)) / 2 * (2 : ℝ) ^ ((2 - α) * (j : ℝ)) * Real.exp (-4)
      = (1 - (2 : ℝ) ^ (-α)) / 2 *
          (((2 : ℝ) ^ (-α)) ^ j * (4 : ℝ) ^ j * Real.exp (-4)) := by
        rw [two_rpow_two_sub_mul]; ring
    _ ≤ (1 - (2 : ℝ) ^ (-α)) / 2 *
          (((2 : ℝ) ^ (-α)) ^ j * (4 : ℝ) ^ j * Real.exp (-((4 : ℝ) ^ j * t))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (exp_single_term_bounds t j hj hj').2.le (by positivity)) hc
    _ ≤ (1 - (2 : ℝ) ^ (-α)) / 2 *
          (∑' k : ℕ, ((2 : ℝ) ^ (-α)) ^ k * (4 : ℝ) ^ k * Real.exp (-((4 : ℝ) ^ k * t))) :=
        mul_le_mul_of_nonneg_left (hs.le_tsum j fun i _ => hn i) hc

/-- **The chosen scale is `√t`.** If `1 ≤ 4ʲ t < 4` then `√t / 2 < 2^(-j) ≤ √t`. With it
`qʲ = (2^(-j))^α` is comparable to `t^(α/2)` and `2 ^ ((2 - α) j)` to `t^(α/2 - 1)`. -/
theorem scale_relation (t : ℝ) (j : ℕ) (hj : 1 ≤ (4 : ℝ) ^ j * t)
    (hj' : (4 : ℝ) ^ j * t < 4) :
    Real.sqrt t / 2 < (2 : ℝ) ^ (-(j : ℝ)) ∧ (2 : ℝ) ^ (-(j : ℝ)) ≤ Real.sqrt t := by
  have h4 : (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hs : (0 : ℝ) < 2 ^ j := by positivity
  rw [h4] at hj hj'
  have ht : 0 < t := by nlinarith
  have e : (((2 : ℝ) ^ j)⁻¹) ^ 2 * (((2 : ℝ) ^ j) ^ 2 * t) = t := by field_simp
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  constructor
  · rw [div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by positivity)]
    calc t = (((2 : ℝ) ^ j)⁻¹) ^ 2 * (((2 : ℝ) ^ j) ^ 2 * t) := e.symm
      _ < (((2 : ℝ) ^ j)⁻¹) ^ 2 * 4 := mul_lt_mul_of_pos_left hj' (by positivity)
      _ = (((2 : ℝ) ^ j)⁻¹ * 2) ^ 2 := by ring
  · rw [Real.le_sqrt (by positivity) ht.le]
    calc (((2 : ℝ) ^ j)⁻¹) ^ 2 = (((2 : ℝ) ^ j)⁻¹) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (((2 : ℝ) ^ j)⁻¹) ^ 2 * (((2 : ℝ) ^ j) ^ 2 * t) :=
          mul_le_mul_of_nonneg_left hj (by positivity)
      _ = t := e

/-! ### Orthogonality for the gradient (the block headed `#gradient`) -/

/-- For a nonzero integer `m`, `∫₀^{2π} cos (m x) dx = 0`. -/
theorem integral_cos_int_mul (m : ℤ) (hm : m ≠ 0) :
    (∫ x in (0 : ℝ)..2 * Real.pi, Real.cos ((m : ℝ) * x)) = 0 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) hm', integral_cos, mul_zero,
    Real.sin_zero, sub_zero,
    show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_int_mul_pi, smul_zero]

/-- **Orthogonality of the lacunary sines.** For natural `j, k`,
`(1/π) ∫₀^{2π} sin (2ᵏ x) sin (2ʲ x) dx` is `1` if `k = j` and `0` otherwise. Proof: the
product-to-sum formula `2 sin a sin b = cos (a - b) - cos (a + b)` and
`integral_cos_int_mul` (the frequency `2ᵏ + 2ʲ` is never zero, and `2ᵏ - 2ʲ = 0` only for
`k = j`). Projecting the series `u_x` onto `sin (2ʲ x)` with it is not proved here. -/
theorem sin_projection (j k : ℕ) :
    1 / Real.pi *
        (∫ x in (0 : ℝ)..2 * Real.pi, Real.sin ((2 : ℝ) ^ k * x) * Real.sin ((2 : ℝ) ^ j * x)) =
      if k = j then 1 else 0 := by
  have hprod : ∀ x : ℝ, Real.sin ((2 : ℝ) ^ k * x) * Real.sin ((2 : ℝ) ^ j * x) =
      (Real.cos ((((2 : ℤ) ^ k - 2 ^ j : ℤ) : ℝ) * x) -
        Real.cos ((((2 : ℤ) ^ k + 2 ^ j : ℤ) : ℝ) * x)) / 2 := by
    intro x
    push_cast
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]
    ring
  have hne2 : (2 : ℤ) ^ k + 2 ^ j ≠ 0 := by positivity
  have hπ := Real.pi_pos
  simp only [hprod]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_int_mul _ hne2]
  split_ifs with hkj
  · subst hkj
    have h0 : (∫ x in (0 : ℝ)..2 * Real.pi,
        Real.cos ((((2 : ℤ) ^ k - 2 ^ k : ℤ) : ℝ) * x)) = 2 * Real.pi := by simp
    rw [h0, sub_zero]
    field_simp
  · have hne : (2 : ℤ) ^ k - 2 ^ j ≠ 0 := fun h =>
      hkj (Int.pow_right_injective (by norm_num) (sub_eq_zero.mp h))
    rw [integral_cos_int_mul _ hne]
    simp

/-! ### The infinite-travel test (items `#travel`, `#average`, `#estimate`) -/

/-- **The strips are disjoint.** With `rₙ = e^(-n²)`, for every `n ≥ 1`:
`(n+1) n² e^(-(2n+1)) < 1`, equivalently `(n+1) r_(n+1) < rₙ / n²`, so the strip
`r_(n+1)/(n+1)² ≤ |x| ≤ (n+1) r_(n+1)` lies strictly inside `|x| < rₙ / n²`. The first
inequality comes from `e^y ≥ y³/6` at `y = 2n + 1` and `6 (n+1) n² < (2n+1)³`. The page uses
`n ≥ 3`; the hypothesis `n ≥ 1` is needed only to divide by `n²`. -/
theorem strip_spacing (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) * (n : ℝ) ^ 2 * Real.exp (-(2 * (n : ℝ) + 1)) < 1 ∧
      ((n : ℝ) + 1) * Real.exp (-((n : ℝ) + 1) ^ 2) < Real.exp (-(n : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hexp := Real.pow_div_factorial_le_exp (2 * (n : ℝ) + 1) (by positivity) 3
  have hf : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hf] at hexp
  have hlt : ((n : ℝ) + 1) * (n : ℝ) ^ 2 < Real.exp (2 * (n : ℝ) + 1) := by nlinarith
  have h1 : ((n : ℝ) + 1) * (n : ℝ) ^ 2 * Real.exp (-(2 * (n : ℝ) + 1)) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact hlt
  refine ⟨h1, ?_⟩
  have e : Real.exp (-((n : ℝ) + 1) ^ 2) =
      Real.exp (-(n : ℝ) ^ 2) * Real.exp (-(2 * (n : ℝ) + 1)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [lt_div_iff₀ (pow_pos hn' 2), e]
  calc ((n : ℝ) + 1) * (Real.exp (-(n : ℝ) ^ 2) * Real.exp (-(2 * (n : ℝ) + 1))) * (n : ℝ) ^ 2
      = Real.exp (-(n : ℝ) ^ 2) *
          (((n : ℝ) + 1) * (n : ℝ) ^ 2 * Real.exp (-(2 * (n : ℝ) + 1))) := by ring
    _ < Real.exp (-(n : ℝ) ^ 2) * 1 := mul_lt_mul_of_pos_left h1 (Real.exp_pos _)
    _ = Real.exp (-(n : ℝ) ^ 2) := mul_one _

/-- **Gaussian normalization.** `∫_ℝ e^(-z²/4) dz = √(4π)`, so the heat kernel
`e^(-(x-y)²/(4t)) / √(4πt)` has total mass one (Mathlib's `integral_gaussian` with
`b = 1/4`). -/
theorem gaussian_normalization :
    (∫ z : ℝ, Real.exp (-z ^ 2 / 4)) = Real.sqrt (4 * Real.pi) := by
  calc (∫ z : ℝ, Real.exp (-z ^ 2 / 4)) = ∫ z : ℝ, Real.exp (-(1 / 4) * z ^ 2) := by
        congr 1; funext z; congr 1; ring
    _ = Real.sqrt (Real.pi / (1 / 4)) := integral_gaussian _
    _ = Real.sqrt (4 * Real.pi) := by congr 1; ring

/-- A jump estimate: if `s = ±1`, `|a - s A| ≤ ea` and `|b + s B| ≤ eb`, then
`A + B - ea - eb ≤ |a - b|`. -/
theorem jump_lower (a b s A B ea eb : ℝ) (hs : s = 1 ∨ s = -1) (ha : |a - s * A| ≤ ea)
    (hb : |b + s * B| ≤ eb) : A + B - ea - eb ≤ |a - b| := by
  obtain ⟨a1, a2⟩ := abs_le.mp ha
  obtain ⟨b1, b2⟩ := abs_le.mp hb
  rcases hs with rfl | rfl
  · exact le_abs.mpr (Or.inl (by linarith))
  · exact le_abs.mpr (Or.inr (by linarith))

/-- **Alternating heights force infinite variation.** If `vₙ` lies within `1/(2n)` of the
alternating height `(-1)ⁿ/n` for every `n ≥ 3` (the page proves this for `vₙ = u(tₙ, 0)`, which
is not proved here), then the consecutive jumps satisfy
`|v_(n+4) - v_(n+3)| ≥ 1/(2(n+4)) + 1/(2(n+3)) ≥ (1/4) · 1/(n+1)`, so their partial sums
diverge by the divergence of the harmonic series
(`Real.tendsto_sum_range_one_div_nat_succ_atTop`). The page then bounds each jump by
`∫ |u_t(t,0)| dt` over disjoint time intervals; that step is not proved here. -/
theorem heights_variation_diverges (v : ℕ → ℝ)
    (hv : ∀ n : ℕ, 3 ≤ n → |v n - (-1 : ℝ) ^ n / (n : ℝ)| ≤ 1 / (2 * (n : ℝ))) :
    Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, |v (n + 4) - v (n + 3)|)
      Filter.atTop Filter.atTop := by
  have key : ∀ n : ℕ, 1 / 4 * (1 / ((n : ℝ) + 1)) ≤ |v (n + 4) - v (n + 3)| := by
    intro n
    have e4 : (-1 : ℝ) ^ (n + 4) / ((n + 4 : ℕ) : ℝ) = (-1) ^ n * (1 / ((n : ℝ) + 4)) := by
      push_cast; ring
    have e4' : 1 / (2 * ((n + 4 : ℕ) : ℝ)) = 1 / (2 * ((n : ℝ) + 4)) := by push_cast; ring
    have e3 : (-1 : ℝ) ^ (n + 3) / ((n + 3 : ℕ) : ℝ) = -((-1) ^ n * (1 / ((n : ℝ) + 3))) := by
      push_cast; ring
    have e3' : 1 / (2 * ((n + 3 : ℕ) : ℝ)) = 1 / (2 * ((n : ℝ) + 3)) := by push_cast; ring
    have ha := hv (n + 4) (by omega)
    have hb := hv (n + 3) (by omega)
    rw [e4, e4'] at ha
    rw [e3, e3', sub_neg_eq_add] at hb
    have hj := jump_lower _ _ _ _ _ _ _ (neg_one_pow_eq_or ℝ n) ha hb
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have g1 : 1 / (8 * ((n : ℝ) + 1)) ≤ 1 / (2 * ((n : ℝ) + 4)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have g2 : 1 / (8 * ((n : ℝ) + 1)) ≤ 1 / (2 * ((n : ℝ) + 3)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have p4 : (n : ℝ) + 4 ≠ 0 := by positivity
    have p3 : (n : ℝ) + 3 ≠ 0 := by positivity
    have p1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have r1 : 1 / ((n : ℝ) + 4) = 2 * (1 / (2 * ((n : ℝ) + 4))) := by field_simp
    have r2 : 1 / ((n : ℝ) + 3) = 2 * (1 / (2 * ((n : ℝ) + 3))) := by field_simp
    have r0 : 1 / 4 * (1 / ((n : ℝ) + 1)) = 2 * (1 / (8 * ((n : ℝ) + 1))) := by
      field_simp; ring
    linarith
  refine Filter.tendsto_atTop_mono (fun N => ?_)
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => key n

/-- **The Dini substitution.** For `0 < ε ≤ 1` and `ω` continuous on `[ε, 1]`, the substitution
`t = r²` gives `∫_{ε²}^{1} ω(√t) / t dt = 2 ∫_ε^1 ω(r) / r dr`
(`intervalIntegral.integral_comp_mul_deriv'`). The lower limit `ε > 0` keeps both integrals
proper; letting `ε → 0` (the page's comparison of `∫₀¹ ω(√t)/t dt` with `2 ∫₀¹ ω(r)/r dr`) is not
proved here. -/
theorem dini_substitution (ω : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hω : ContinuousOn ω (Set.Icc ε 1)) :
    (∫ t in ε ^ 2..1, ω (Real.sqrt t) / t) = 2 * ∫ r in ε..1, ω r / r := by
  have hu : Set.uIcc ε 1 = Set.Icc ε 1 := Set.uIcc_of_le hε1
  have h1 : ∀ x ∈ Set.uIcc ε 1, HasDerivAt (fun r : ℝ => r ^ 2) (2 * x) x := fun x _ => by
    simpa using hasDerivAt_pow 2 x
  have h2 : ContinuousOn (fun r : ℝ => 2 * r) (Set.uIcc ε 1) := by fun_prop
  have h3 : ContinuousOn (fun t : ℝ => ω (Real.sqrt t) / t)
      ((fun r : ℝ => r ^ 2) '' Set.uIcc ε 1) := by
    rw [hu]
    apply ContinuousOn.div
    · refine hω.comp Real.continuous_sqrt.continuousOn ?_
      rintro _ ⟨r, hr, rfl⟩
      change Real.sqrt (r ^ 2) ∈ Set.Icc ε 1
      rw [Real.sqrt_sq (by linarith [hr.1])]
      exact hr
    · exact continuousOn_id
    · rintro _ ⟨r, hr, rfl⟩
      exact pow_ne_zero 2 (by linarith [hr.1] : (0 : ℝ) < r).ne'
  have key := intervalIntegral.integral_comp_mul_deriv' h1 h2 h3
  have key' : (∫ x in ε..1, ω (Real.sqrt (x ^ 2)) / x ^ 2 * (2 * x)) =
      ∫ t in ε ^ 2..1, ω (Real.sqrt t) / t := by
    simpa only [Function.comp_apply, one_pow] using key
  rw [← key', ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [hu] at hx
  have hx0 : 0 < x := by linarith [hx.1]
  rw [Real.sqrt_sq hx0.le]
  field_simp

end RicciFlow.Analysis.LacunaryHeatRipples
