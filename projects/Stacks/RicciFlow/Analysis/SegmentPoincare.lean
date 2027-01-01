/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Constants in the segment inequality and the local Poincaré inequality

Source: Differential Geometry Stacks Project, *Geometric analysis — harmonic functions —
segments* (`threetheorems/geometric-analysis/harmonic-functions/segments.html`, sections
`#theorem`, `#segment`, `#proof`, `#halves`, `#poincare`, `#estimate`, `#domain`).

On a complete manifold with nonnegative Ricci curvature, write `B` for a ball of radius `R`,
`V = |B|` for its volume and, for a nonnegative function `f`, write `I_f(x, y)` for the integral
of `f` along a minimal geodesic from `x` to `y`. The Cheeger–Colding segment inequality reads
`∫_{B×B} I_f ≤ 2^{n+1} R V ∫_{2B} f`, and it gives the local Poincaré inequality
`∫_B |h - h̄|² ≤ 2^{n+1} R² ∫_{2B} |∇h|²` (with the average `h̄` taken over `B`).
The geometric input (the Bishop–Gromov comparison of Jacobians along geodesics, and the
fact that a segment between two points of `B` stays in `2B`) is **not proved here**.
This file checks the elementary steps that produce the constants:

* `sum_sum_sq_sub`, `integral_integral_sq_sub`: the variance identity
  `∫∫ (h(y) - h(x))² = 2 V ∫ (h - h̄)²`, for finite weights and for a finite measure;
* `sq_intervalIntegral_le`: the Cauchy–Schwarz inequality `(∫₀^ℓ g)² ≤ ℓ ∫₀^ℓ g²`;
* `sq_sub_le_of_hasDerivAt`: along one segment, `(φ(ℓ) - φ(0))² ≤ ℓ ∫₀^ℓ G²` when `|φ'| ≤ G`
  (applied to `φ = h ∘ γ`, `G = |∇h| ∘ γ`, this is `|h(y) - h(x)|² ≤ ℓ I_{|∇h|²}(x, y)`);
* `farHalf_ratio_le`, `nearHalf_ratio_unbounded`: the model ratio `(ℓ / s)^{n-1}` (the
  Bishop–Gromov upper bound for the Jacobian ratio, not the Jacobian ratio of a particular
  manifold) is at most `2^{n-1}` on the far half `s ∈ [ℓ/2, ℓ]`; for `n ≥ 2` and `ℓ > 0` it is
  unbounded on the near half `0 < s < ℓ/2`. For `n = 1` the exponent is zero and the ratio is
  identically `1`;
* `segment_constant`, `poincare_of_segment`: the bookkeeping of the powers of two;
* `line_doubleIntegral_abs_sub`: the one-dimensional sanity case on `[-R, R]`.
-/

namespace RicciFlow.Analysis.SegmentPoincare

open MeasureTheory

/-- **Variance identity, finite form.** For real weights `w x` with total weight
`V = ∑ x, w x ≠ 0` and weighted average `h̄ = (∑ x, w x h x) / V`,
`∑ x, ∑ y, w x w y (h y - h x)² = 2 V ∑ x, w x (h x - h̄)²`.
Both sides equal `2 V ∑ w h² - 2 (∑ w h)²`; the hypothesis `V ≠ 0` is used only to cancel
`V` in the average. Nonnegativity of the weights is not needed. -/
theorem sum_sum_sq_sub {ι : Type*} [Fintype ι] (w h : ι → ℝ) (hV : ∑ x, w x ≠ 0) :
    ∑ x, ∑ y, w x * w y * (h y - h x) ^ 2 =
      2 * (∑ x, w x) * ∑ x, w x * (h x - (∑ y, w y * h y) / ∑ y, w y) ^ 2 := by
  set V := ∑ x, w x with hVdef
  set A := ∑ x, w x * h x ^ 2 with hA
  set B := ∑ x, w x * h x with hB
  set c := B / V with hc
  have inner : ∀ x, ∑ y, w x * w y * (h y - h x) ^ 2 =
      w x * A - w x * h x * (2 * B) + w x * h x ^ 2 * V := by
    intro x
    simp only [hA, hB, hVdef, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have lhs : ∑ x, ∑ y, w x * w y * (h y - h x) ^ 2 = V * A - B * (2 * B) + A * V := by
    rw [Finset.sum_congr rfl fun x _ => inner x, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  have rhs : ∑ x, w x * (h x - c) ^ 2 = A - B * (2 * c) + V * c ^ 2 := by
    have e : ∀ x, w x * (h x - c) ^ 2 = w x * h x ^ 2 - w x * h x * (2 * c) + w x * c ^ 2 :=
      fun x => by ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul]
  rw [lhs, rhs, hc]
  field_simp
  ring

/-- **Variance identity, measure form.** Let `μ` be a finite measure with total mass
`V = μ.real univ > 0`, and let `h` be square integrable, with mean `h̄ = (∫ h dμ) / V`. Then
`∫∫ (h(y) - h(x))² dμ(y) dμ(x) = 2 V ∫ (h - h̄)² dμ`.
Square integrability (with finiteness of `μ`) makes `h` and `h²` integrable, which justifies
expanding the square; the cross term contributes `-2 (∫ h)²`. Positivity of `V` is used to
cancel `V` in the mean. -/
theorem integral_integral_sq_sub {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (h : α → ℝ) (hh : MemLp h 2 μ) (hV : 0 < μ.real Set.univ) :
    (∫ x, ∫ y, (h y - h x) ^ 2 ∂μ ∂μ) =
      2 * μ.real Set.univ * ∫ x, (h x - (∫ y, h y ∂μ) / μ.real Set.univ) ^ 2 ∂μ := by
  have hI : Integrable h μ := hh.integrable one_le_two
  have hI2 : Integrable (fun x => h x ^ 2) μ := hh.integrable_sq
  set V := μ.real Set.univ with hVdef
  set A := ∫ x, h x ^ 2 ∂μ with hA
  set B := ∫ x, h x ∂μ with hB
  set c := B / V with hc
  have inner : ∀ x, ∫ y, (h y - h x) ^ 2 ∂μ = A - 2 * h x * B + V * h x ^ 2 := by
    intro x
    have e : (fun y => (h y - h x) ^ 2) = fun y => h y ^ 2 - (2 * h x) * h y + h x ^ 2 := by
      funext y; ring
    have i1 : Integrable (fun y => h y ^ 2 - 2 * h x * h y) μ := hI2.sub (hI.const_mul _)
    rw [e, integral_add i1 (integrable_const _),
      integral_sub hI2 (hI.const_mul _), integral_const_mul, integral_const, smul_eq_mul]
  have lhs : (∫ x, ∫ y, (h y - h x) ^ 2 ∂μ ∂μ) = V * A - 2 * B * B + V * A := by
    have e : (fun x => ∫ y, (h y - h x) ^ 2 ∂μ) =
        fun x => A - (2 * B) * h x + V * h x ^ 2 := by
      funext x; rw [inner x]; ring
    have i1 : Integrable (fun x => A - 2 * B * h x) μ := (integrable_const _).sub (hI.const_mul _)
    have i2 : Integrable (fun x => V * h x ^ 2) μ := hI2.const_mul _
    rw [e, integral_add i1 i2,
      integral_sub (integrable_const _) (hI.const_mul _), integral_const_mul,
      integral_const_mul, integral_const, smul_eq_mul]
  have rhs : ∫ x, (h x - c) ^ 2 ∂μ = A - 2 * c * B + V * c ^ 2 := by
    have e : (fun x => (h x - c) ^ 2) = fun x => h x ^ 2 - (2 * c) * h x + c ^ 2 := by
      funext x; ring
    have i1 : Integrable (fun x => h x ^ 2 - 2 * c * h x) μ := hI2.sub (hI.const_mul _)
    rw [e, integral_add i1 (integrable_const _),
      integral_sub hI2 (hI.const_mul _), integral_const_mul, integral_const, smul_eq_mul]
  rw [lhs, rhs, hc]
  field_simp
  ring

/-- **Cauchy–Schwarz on an interval.** For `ℓ ≥ 0` and `g` with `g` and `g²` integrable on
`[0, ℓ]`, `(∫₀^ℓ g)² ≤ ℓ ∫₀^ℓ g²`. The proof integrates `(ℓ g - c)² ≥ 0`, where
`c = ∫₀^ℓ g`, which gives `ℓ (ℓ ∫ g² - c²) ≥ 0`; the case `ℓ = 0` is trivial. The factor `ℓ`
(the length of the segment) cannot be dropped. -/
theorem sq_intervalIntegral_le (ℓ : ℝ) (g : ℝ → ℝ) (hℓ : 0 ≤ ℓ)
    (hg : IntervalIntegrable g volume 0 ℓ)
    (hg2 : IntervalIntegrable (fun s => g s ^ 2) volume 0 ℓ) :
    (∫ s in (0 : ℝ)..ℓ, g s) ^ 2 ≤ ℓ * ∫ s in (0 : ℝ)..ℓ, g s ^ 2 := by
  set c := ∫ s in (0 : ℝ)..ℓ, g s with hc
  set A := ∫ s in (0 : ℝ)..ℓ, g s ^ 2 with hA
  have key : 0 ≤ ∫ s in (0 : ℝ)..ℓ, (ℓ * g s - c) ^ 2 :=
    intervalIntegral.integral_nonneg hℓ fun _ _ => sq_nonneg _
  have expand : ∫ s in (0 : ℝ)..ℓ, (ℓ * g s - c) ^ 2 = ℓ ^ 2 * A - 2 * ℓ * c * c + ℓ * c ^ 2 := by
    have e : (fun s => (ℓ * g s - c) ^ 2) = fun s => ℓ ^ 2 * g s ^ 2 - (2 * ℓ * c) * g s + c ^ 2 :=
      by funext s; ring
    rw [e, intervalIntegral.integral_add ((hg2.const_mul _).sub (hg.const_mul _))
        intervalIntegrable_const,
      intervalIntegral.integral_sub (hg2.const_mul _) (hg.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hprod : 0 ≤ ℓ * (ℓ * A - c ^ 2) := by nlinarith [key, expand]
  rcases hℓ.eq_or_lt with h0 | hpos
  · subst h0
    simp [hc]
  · have := (mul_nonneg_iff_of_pos_left hpos).mp hprod
    linarith

/-- **The estimate along one segment.** Let `ℓ ≥ 0`, let `φ` have derivative `φ'` at every
point of `[0, ℓ]` with `φ'` continuous on `[0, ℓ]`, and let `|φ'| ≤ G` on `[0, ℓ]` with `G²`
integrable there. Then `(φ(ℓ) - φ(0))² ≤ ℓ ∫₀^ℓ G²`.
The fundamental theorem of calculus (using the derivative and the continuity of `φ'`) writes
`φ(ℓ) - φ(0) = ∫₀^ℓ φ'`; Cauchy–Schwarz (`sq_intervalIntegral_le`) bounds its square by
`ℓ ∫ φ'²`, and `|φ'| ≤ G` bounds `∫ φ'²` by `∫ G²`. With `φ = h ∘ γ` for a unit-speed
minimal geodesic `γ` of length `ℓ` and `G = |∇h| ∘ γ`, this is
`|h(y) - h(x)|² ≤ ℓ I_{|∇h|²}(x, y)`; that application is not proved here. -/
theorem sq_sub_le_of_hasDerivAt (ℓ : ℝ) (φ φ' G : ℝ → ℝ) (hℓ : 0 ≤ ℓ)
    (hderiv : ∀ s ∈ Set.Icc 0 ℓ, HasDerivAt φ (φ' s) s) (hcont : ContinuousOn φ' (Set.Icc 0 ℓ))
    (hbound : ∀ s ∈ Set.Icc 0 ℓ, |φ' s| ≤ G s)
    (hG2 : IntervalIntegrable (fun s => G s ^ 2) volume 0 ℓ) :
    (φ ℓ - φ 0) ^ 2 ≤ ℓ * ∫ s in (0 : ℝ)..ℓ, G s ^ 2 := by
  have hu : Set.uIcc 0 ℓ = Set.Icc 0 ℓ := Set.uIcc_of_le hℓ
  rw [← hu] at hcont hderiv
  have hint : IntervalIntegrable φ' volume 0 ℓ := hcont.intervalIntegrable
  have hsq : IntervalIntegrable (fun s => φ' s ^ 2) volume 0 ℓ :=
    (hcont.pow 2).intervalIntegrable
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  calc (∫ s in (0 : ℝ)..ℓ, φ' s) ^ 2 ≤ ℓ * ∫ s in (0 : ℝ)..ℓ, φ' s ^ 2 :=
        sq_intervalIntegral_le ℓ φ' hℓ hint hsq
    _ ≤ ℓ * ∫ s in (0 : ℝ)..ℓ, G s ^ 2 := by
        refine mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on hℓ hsq hG2 fun s hs => ?_) hℓ
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbound s hs) 2

/-- **The density ratio on the far half.** For `0 < s` with `s ≤ ℓ ≤ 2 s` (the far half
`s ∈ [ℓ/2, ℓ]` of a segment of length `ℓ`), `(ℓ / s)^{n-1} ≤ 2^{n-1}` (natural subtraction;
for `n = 0` both sides are `1`). The hypothesis `s ≤ ℓ` gives `ℓ / s ≥ 0`, and `ℓ ≤ 2 s` gives
`ℓ / s ≤ 2`. This bounds the model ratio, the Bishop–Gromov upper bound for the Jacobian
ratio, used in the segment inequality after the endpoints are interchanged on the near half. -/
theorem farHalf_ratio_le (n : ℕ) (s ℓ : ℝ) (hs : 0 < s) (hsl : s ≤ ℓ) (hls : ℓ ≤ 2 * s) :
    (ℓ / s) ^ (n - 1) ≤ 2 ^ (n - 1) := by
  have h0 : 0 ≤ ℓ / s := div_nonneg (hs.le.trans hsl) hs.le
  have h2 : ℓ / s ≤ 2 := (div_le_iff₀ hs).2 (by linarith)
  exact pow_le_pow_left₀ h0 h2 _

/-- **The near half is unbounded.** For `n ≥ 2` and `ℓ > 0`, the model ratio `(ℓ / s)^{n-1}`
exceeds every bound `M` at some `s ∈ (0, ℓ/2)`. The hypothesis `n ≥ 2` is needed: for `n = 1`
the exponent `n - 1` is zero and the ratio is identically `1`.
This is why the proof does not bound the ratio from one fixed endpoint along the whole
segment and treats the two halves from opposite ends; that this choice is forced in the
segment inequality is not proved here. -/
theorem nearHalf_ratio_unbounded (n : ℕ) (ℓ M : ℝ) (hn : 2 ≤ n) (hℓ : 0 < ℓ) :
    ∃ s, 0 < s ∧ s < ℓ / 2 ∧ M < (ℓ / s) ^ (n - 1) := by
  set t := max M 0 + 3
  have htM : M < t := by have := le_max_left M 0; linarith
  have ht1 : 1 ≤ t := by have := le_max_right M 0; linarith
  have ht2 : 2 < t := by have := le_max_right M 0; linarith
  refine ⟨ℓ / t, div_pos hℓ (by linarith), div_lt_div_of_pos_left hℓ two_pos ht2, ?_⟩
  rw [div_div_cancel₀ hℓ.ne']
  exact htM.trans_le (le_self_pow₀ ht1 (by omega))

/-- **The constant of the segment inequality.** For `n ≥ 1`,
`2 V (2 R) 2^{n-1} = 2^{n+1} R V`: the factor `2` from the two halves, the length bound
`ℓ ≤ 2R`, and the far-half density ratio `2^{n-1}` combine into `2^{n+1} R V`. The hypothesis
`n ≥ 1` is needed: for `n = 0` the left side is `4 R V` and the right side `2 R V`. -/
theorem segment_constant (n : ℕ) (R V : ℝ) (hn : 1 ≤ n) :
    2 * V * (2 * R) * 2 ^ (n - 1) = 2 ^ (n + 1) * R * V := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

/-- **Assembly of the local Poincaré constant.** Let `R ≥ 0` and `V > 0`. If
`2 V X ≤ 2 R Y` (variance identity, the bound along each segment and `ℓ ≤ 2R`; here
`X = ∫_B |h - h̄|²` and `Y = ∫_{B×B} I_{|∇h|²}`) and `Y ≤ 2^{n+1} R V Z` (the segment
inequality with `f = |∇h|²`, `Z = ∫_{2B} |∇h|²`), then `X ≤ 2^{n+1} R² Z`.
`R ≥ 0` lets the second bound be multiplied by `2R`, and `V > 0` lets `2V` be cancelled.
The geometric inputs `X`, `Y`, `Z` are abstract real numbers here. -/
theorem poincare_of_segment (n : ℕ) (R V X Y Z : ℝ) (hR : 0 ≤ R) (hV : 0 < V)
    (hXY : 2 * V * X ≤ 2 * R * Y) (hYZ : Y ≤ 2 ^ (n + 1) * R * V * Z) :
    X ≤ 2 ^ (n + 1) * R ^ 2 * Z := by
  have h : 2 * V * X ≤ 2 * V * (2 ^ (n + 1) * R ^ 2 * Z) :=
    calc 2 * V * X ≤ 2 * R * Y := hXY
      _ ≤ 2 * R * (2 ^ (n + 1) * R * V * Z) := mul_le_mul_of_nonneg_left hYZ (by positivity)
      _ = 2 * V * (2 ^ (n + 1) * R ^ 2 * Z) := by ring
  exact le_of_mul_le_mul_left h (by positivity)

/-- The inner integral of the one-dimensional sanity case: for `x ∈ [-R, R]`,
`∫_{-R}^{R} |x - y| dy = x² + R²`. -/
theorem integral_abs_sub_of_mem (R x : ℝ) (hx : x ∈ Set.Icc (-R) R) :
    (∫ y in -R..R, |x - y|) = x ^ 2 + R ^ 2 := by
  have hc : ∀ a b : ℝ, IntervalIntegrable (fun y => |x - y|) volume a b :=
    fun a b => (by fun_prop : Continuous fun y : ℝ => |x - y|).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc (-R) x) (hc x R)]
  have h1 : (∫ y in -R..x, |x - y|) = ∫ y in -R..x, (x - y) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hx.1] at hy
    exact abs_of_nonneg (by linarith [hy.2])
  have h2 : (∫ y in x..R, |x - y|) = ∫ y in x..R, (y - x) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hx.2] at hy
    rw [abs_sub_comm]
    exact abs_of_nonneg (by linarith [hy.1])
  have hid : ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ => y) volume a b :=
    fun a b => continuous_id.intervalIntegrable a b
  rw [h1, h2, intervalIntegral.integral_sub intervalIntegrable_const (hid _ _),
    intervalIntegral.integral_sub (hid _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id, integral_id,
    smul_eq_mul, smul_eq_mul]
  ring

/-- **One-dimensional sanity case.** On the Euclidean line (`n = 1`) with `B = [-R, R]`,
`R ≥ 0`, `f ≡ 1` and `I_f(x, y) = |x - y|`:
`∫_{-R}^{R} ∫_{-R}^{R} |x - y| dy dx = 8 R³ / 3`, which is at most the segment-inequality
bound `2^{1+1} R V ∫_{2B} f = 2² · R · (2R) · (4R) = 32 R³`. -/
theorem line_doubleIntegral_abs_sub (R : ℝ) (hR : 0 ≤ R) :
    (∫ x in -R..R, ∫ y in -R..R, |x - y|) = 8 * R ^ 3 / 3 ∧
      (∫ x in -R..R, ∫ y in -R..R, |x - y|) ≤ 2 ^ (1 + 1) * R * (2 * R) * (4 * R) := by
  have hval : (∫ x in -R..R, ∫ y in -R..R, |x - y|) = 8 * R ^ 3 / 3 := by
    have e : (∫ x in -R..R, ∫ y in -R..R, |x - y|) = ∫ x in -R..R, (x ^ 2 + R ^ 2) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact integral_abs_sub_of_mem R x hx
    rw [e, intervalIntegral.integral_add ((continuous_pow 2).intervalIntegrable _ _)
        intervalIntegrable_const, integral_pow, intervalIntegral.integral_const, smul_eq_mul]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  nlinarith [pow_nonneg hR 3]

end RicciFlow.Analysis.SegmentPoincare
