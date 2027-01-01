/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Normal length factor and tube areas on a hyperbolic cylinder

Source: ricciflow.org, *Three theorems*, geometric analysis, harmonic functions,
`equality-curves.html` (sections `#density`, `#jacobi`, `#areas`, `#rates`, `#parallel`,
`#waves`).

Fix `a > 0` and the hyperbolic cylinder `g = dr² + cosh²(a r) dx²`, of constant curvature
`-a²`. Let a curve have unit tangent `T`, a chosen unit normal `ν` and geodesic curvature `k`,
with the page's sign convention `∇_T ν = k T` (so `∇_T T = -k ν`). Push the curve along the
normal geodesics `t ↦ exp(t ν)` for signed distance `t`. Along each normal geodesic the
variation field is a Jacobi field `Y = J T`, with `T` parallel transported along the geodesic
and the *normal length factor* `J(t) = cosh (a t) + (k / a) sinh (a t)` a signed coefficient:
it solves `J'' = a² J`, `J(0) = 1`, `J'(0) = k`. The length element of the pushed curve is the
original one times `|J|`, not `J`. When `|k| ≤ a`, `J > 0` (`exp_neg_abs_le_lengthFactor`), so
the two agree; when `|k| > a`, `J` changes sign and the integrals of `J` below are signed.
(The identification of `J` with the geometric Jacobi field, and the global normal coordinates
that count each point of a tube once, are from the page and not proved here; this file proves
the scalar facts used there.)

* `lengthFactor_jacobi`: `J` solves `J'' = a² J`, `J(0) = 1`, `J'(0) = k`.
* `exp_neg_abs_le_lengthFactor`: if `|k| ≤ a` then `J(t) ≥ e^{-a|t|} > 0` for all `t`
  (no focusing); `lengthFactor_self`: equality cases `k = ±a`.
* `lengthFactor_focus`: if `|k| > a` then `J` vanishes at an explicit time `t₀`.
* `integral_lengthFactor`, `sum_integral_lengthFactor`: the signed one-sided integrals of `J`,
  `A±(R) = L S(R) ± H (cosh (a R) - 1) / a²`, with `S(R) = sinh (a R) / a`, total length `L`
  and total curvature `H` (finite weighted family, measure-free form). They are the tube areas
  on the positive and negative normal sides when `J > 0` there, for instance when `|k| ≤ a`.
* `cosh_sub_one_div_sinh`, `tendsto_cosh_sub_one_div_sinh`, `tendsto_tube_rates`: the rates
  `A±(R) / S(R) → L ± H / a`.
* `parallel_hasDerivAt`, `parallel_waist`, `parallel_circle`: the parallel family
  `L(t) = L cosh (a t) + (H / a) sinh (a t)` (the integral of `J` over the curve, which is the
  length of the parallel curve when `J > 0`), its unique waist and minimal length
  `√(L² - H² / a²)` when `|H| < a L`, and the parallel circles.
* `wave_curvature_lt_one`, `one_lt_wave_curvature`: two numerical certificates (`a = 1`).
-/

namespace RicciFlow.Analysis.HyperbolicCylinderTubes

/-- The normal length factor `J(t) = cosh (a t) + (k / a) sinh (a t)` on a hyperbolic
cylinder of curvature `-a²`, for a curve of geodesic curvature `k` pushed a signed normal
distance `t`. It is the solution of `J'' = a² J`, `J(0) = 1`, `J'(0) = k` when `a ≠ 0`. It is the
signed coefficient in the Jacobi field `Y = J T` (`T` parallel transported); the length density
of the pushed curve is `|J|`. -/
noncomputable def lengthFactor (a k t : ℝ) : ℝ :=
  Real.cosh (a * t) + k / a * Real.sinh (a * t)

/-- The derivative `J'(t) = a sinh (a t) + k cosh (a t)` of the normal length factor. -/
noncomputable def lengthFactorDeriv (a k t : ℝ) : ℝ :=
  a * Real.sinh (a * t) + k * Real.cosh (a * t)

/-- The quantity `S(R) = sinh (a R) / a`. For a geodesic (`k = 0`) it is the area swept by a
unit length of the curve pushed to distance `R` (not proved here). -/
noncomputable def sinhRadius (a R : ℝ) : ℝ := Real.sinh (a * R) / a

/-- The quantity `L(t) = L cosh (a t) + (H / a) sinh (a t)` at signed distance `t`, for a curve
of length `L` and total geodesic curvature `H`. It is the integral of the signed factor `J` over
the curve; it is the length of the parallel curve when `J > 0` along the curve, and in general
that length is the integral of `|J|`. -/
noncomputable def parallelLength (a L H t : ℝ) : ℝ :=
  L * Real.cosh (a * t) + H / a * Real.sinh (a * t)

/-- The quantity `H(t) = a L sinh (a t) + H cosh (a t)`, the integral of `J'` over the curve; it
is the derivative of `parallelLength` in `t` (see `parallel_hasDerivAt`). When `J > 0` along the
curve it is the total geodesic curvature of the parallel curve. -/
noncomputable def parallelCurvature (a L H t : ℝ) : ℝ :=
  a * L * Real.sinh (a * t) + H * Real.cosh (a * t)

private lemma hasDerivAt_cosh_mul (a s : ℝ) :
    HasDerivAt (fun x => Real.cosh (a * x)) (a * Real.sinh (a * s)) s :=
  ((hasDerivAt_id' (x := s)).const_mul a).cosh.congr_deriv (by ring)

private lemma hasDerivAt_sinh_mul (a s : ℝ) :
    HasDerivAt (fun x => Real.sinh (a * x)) (a * Real.cosh (a * s)) s :=
  ((hasDerivAt_id' (x := s)).const_mul a).sinh.congr_deriv (by ring)

private lemma exp_mul_exp_neg (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
  rw [← Real.exp_add, show x + -x = 0 by ring, Real.exp_zero]

/-- **Jacobi problem.** For `a ≠ 0` the normal length factor `J = lengthFactor a k` has
derivative `J' = lengthFactorDeriv a k`, second derivative `a² J`, and initial data
`J(0) = 1`, `J'(0) = k`. The hypothesis `a ≠ 0` cancels the `1 / a` in `(k / a) sinh (a t)`. -/
theorem lengthFactor_jacobi {a : ℝ} (ha : a ≠ 0) (k t : ℝ) :
    HasDerivAt (lengthFactor a k) (lengthFactorDeriv a k t) t ∧
      HasDerivAt (lengthFactorDeriv a k) (a ^ 2 * lengthFactor a k t) t ∧
      lengthFactor a k 0 = 1 ∧ lengthFactorDeriv a k 0 = k := by
  have hc := hasDerivAt_cosh_mul a t
  have hs := hasDerivAt_sinh_mul a t
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (hc.add (hs.const_mul (k / a))).congr_deriv ?_
    rw [lengthFactorDeriv]
    linear_combination (k * Real.cosh (a * t)) * mul_inv_cancel₀ ha
  · refine ((hs.const_mul a).add (hc.const_mul k)).congr_deriv ?_
    rw [lengthFactor]
    linear_combination (-(k * a * Real.sinh (a * t))) * mul_inv_cancel₀ ha
  · simp [lengthFactor]
  · simp [lengthFactorDeriv]

/-- **No focusing.** If `a > 0` and `|k| ≤ a`, then `J(t) ≥ e^{-a|t|}` for every `t`; in
particular `J > 0`. Writing `c = k / a ∈ [-1, 1]`,
`J = ((1 + c) e^{a t} + (1 - c) e^{-a t}) / 2`, and both exponentials are at least
`e^{-a|t|}`; the hypothesis `|k| ≤ a` makes both weights `1 ± c` nonnegative. -/
theorem exp_neg_abs_le_lengthFactor {a k : ℝ} (ha : 0 < a) (hk : |k| ≤ a) (t : ℝ) :
    Real.exp (-(a * |t|)) ≤ lengthFactor a k t := by
  have hc1 : -1 ≤ k / a := by
    rw [le_div_iff₀ ha]; linarith [neg_abs_le k]
  have hc2 : k / a ≤ 1 := by
    rw [div_le_iff₀ ha]; linarith [le_abs_self k]
  have hx : a * |t| = |a * t| := by rw [abs_mul, abs_of_pos ha]
  have h1 : Real.exp (-|a * t|) ≤ Real.exp (a * t) :=
    Real.exp_le_exp.mpr (by linarith [neg_abs_le (a * t)])
  have h2 : Real.exp (-|a * t|) ≤ Real.exp (-(a * t)) :=
    Real.exp_le_exp.mpr (by linarith [le_abs_self (a * t)])
  rw [lengthFactor, Real.cosh_eq, Real.sinh_eq, hx]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 + k / a),
    mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - k / a)]

/-- **Borderline curvature.** For `k = a` the length factor is `e^{a t}` and for `k = -a` it is
`e^{-a t}`; so the bound of `exp_neg_abs_le_lengthFactor` is attained for `t ≥ 0` when
`k = -a`, and for `t ≤ 0` when `k = a`. -/
theorem lengthFactor_self {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    lengthFactor a a t = Real.exp (a * t) ∧ lengthFactor a (-a) t = Real.exp (-(a * t)) := by
  constructor
  · rw [lengthFactor, div_self ha, one_mul, Real.cosh_add_sinh]
  · rw [lengthFactor, neg_div, div_self ha, neg_one_mul, ← sub_eq_add_neg, Real.cosh_sub_sinh]

/-- **Focusing when `|k| > a`.** If `a > 0` and `|k| > a`, then `q = (k + a) / (k - a) > 0`, and
at `t₀ = -(1 / (2 a)) log q` the length factor vanishes, with `tanh (a t₀) = -a / k`.
Indeed `e^{2 a t₀} = (k - a) / (k + a)`, and `2 a e^{a t₀} J(t₀) = (a + k) e^{2 a t₀} + (a - k)`.
-/
theorem lengthFactor_focus {a k : ℝ} (ha : 0 < a) (hk : a < |k|) :
    0 < (k + a) / (k - a) ∧
      ∀ t₀ : ℝ, t₀ = -(1 / (2 * a)) * Real.log ((k + a) / (k - a)) →
        lengthFactor a k t₀ = 0 ∧ Real.tanh (a * t₀) = -(a / k) := by
  have hcase : a < k ∨ k < -a := by
    rcases le_or_gt 0 k with h | h
    · left; rwa [abs_of_nonneg h] at hk
    · right; rw [abs_of_neg h] at hk; linarith
  have hka : k + a ≠ 0 := by rcases hcase with h | h <;> intro h' <;> linarith
  have hk0 : k ≠ 0 := by rcases hcase with h | h <;> intro h' <;> linarith
  have hq : 0 < (k + a) / (k - a) := by
    rcases hcase with h | h
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  refine ⟨hq, fun t₀ ht₀ => ?_⟩
  have hu := mul_inv_cancel₀ ha.ne'
  have hsum : a * t₀ + a * t₀ = -Real.log ((k + a) / (k - a)) := by
    rw [ht₀]
    linear_combination (-Real.log ((k + a) / (k - a))) * hu
  have hEE : Real.exp (a * t₀) * Real.exp (a * t₀) = (k - a) / (k + a) := by
    rw [← Real.exp_add, hsum, Real.exp_neg, Real.exp_log hq, inv_div]
  have hE : (k + a) * (Real.exp (a * t₀) * Real.exp (a * t₀)) = k - a := by
    rw [hEE]; field_simp
  have hEF := exp_mul_exp_neg (a * t₀)
  have hJ : Real.cosh (a * t₀) + k / a * Real.sinh (a * t₀) = 0 := by
    rw [Real.cosh_eq, Real.sinh_eq]
    linear_combination (Real.exp (-(a * t₀)) * a⁻¹ / 2) * hE +
      (-(Real.exp (a * t₀) / 2) - k * a⁻¹ * Real.exp (a * t₀) / 2) * hEF +
      (-(Real.exp (a * t₀) * Real.exp (a * t₀) * Real.exp (-(a * t₀))) / 2 -
        Real.exp (-(a * t₀)) / 2) * hu
  refine ⟨hJ, ?_⟩
  rw [Real.tanh_eq_sinh_div_cosh, div_eq_iff (Real.cosh_pos _).ne']
  linear_combination (a / k) * hJ +
    (-(Real.sinh (a * t₀) * k * k⁻¹)) * hu + (-Real.sinh (a * t₀)) * mul_inv_cancel₀ hk0

private lemma integral_lengthFactor_aux {a : ℝ} (ha : a ≠ 0) (k R : ℝ) :
    (∫ t in (0 : ℝ)..R, lengthFactor a k t) =
      sinhRadius a R + k * (Real.cosh (a * R) - 1) / a ^ 2 := by
  have hcont : Continuous (lengthFactor a k) :=
    continuous_iff_continuousAt.2 fun x => (lengthFactor_jacobi ha k x).1.continuousAt
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) R, HasDerivAt
      (fun x => a⁻¹ * Real.sinh (a * x) + k / a ^ 2 * Real.cosh (a * x))
      (lengthFactor a k x) x := fun x _ =>
    (((hasDerivAt_sinh_mul a x).const_mul a⁻¹).add
      ((hasDerivAt_cosh_mul a x).const_mul (k / a ^ 2))).congr_deriv (by
        rw [lengthFactor]
        linear_combination
          (Real.cosh (a * x) + k * a⁻¹ * Real.sinh (a * x)) * mul_inv_cancel₀ ha)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
  simp only [sinhRadius, mul_zero, Real.sinh_zero, Real.cosh_zero]
  ring

/-- **Tube integrals of one curve.** For `a ≠ 0`, the integral on the chosen positive normal
side, `∫₀^R J(t) dt`, equals `S(R) + k (cosh (a R) - 1) / a²`, and the integral on the negative
side, `∫₀^R J(-t) dt`, equals `S(R) - k (cosh (a R) - 1) / a²`, where `S(R) = sinh (a R) / a`.
These integrals are signed. They are the areas swept by a unit length of the curve only when
`J > 0` on the range (for instance `a > 0` and `|k| ≤ a`) and each point is counted once. For
`a = 1`, `k = -3`, `R = log 3` the positive-side integral is `4/3 - 3 (5/3 - 1) = -2/3`. The
antiderivative is `sinh (a t) / a + (k / a²) cosh (a t)`; the reflection `J_k(-t) = J_{-k}(t)`
gives the second formula. -/
theorem integral_lengthFactor {a : ℝ} (ha : a ≠ 0) (k R : ℝ) :
    (∫ t in (0 : ℝ)..R, lengthFactor a k t) =
        sinhRadius a R + k * (Real.cosh (a * R) - 1) / a ^ 2 ∧
      (∫ t in (0 : ℝ)..R, lengthFactor a k (-t)) =
        sinhRadius a R - k * (Real.cosh (a * R) - 1) / a ^ 2 := by
  refine ⟨integral_lengthFactor_aux ha k R, ?_⟩
  have hneg : ∀ t, lengthFactor a k (-t) = lengthFactor a (-k) t := by
    intro t
    simp only [lengthFactor, mul_neg, Real.cosh_neg, Real.sinh_neg]
    ring
  simp_rw [hneg]
  rw [integral_lengthFactor_aux ha (-k) R]
  ring

/-- **Tube integrals of a family (Fubini form).** For a finite family of arcs with weights
(lengths) `w i` and geodesic curvatures `k i`, put `L = ∑ w i` and `H = ∑ w i k i`. Then
`A₊(R) = ∑ w i ∫₀^R J_{k i} = L S(R) + H (cosh (a R) - 1) / a²`,
`A₋(R) = ∑ w i ∫₀^R J_{k i}(-t) = L S(R) - H (cosh (a R) - 1) / a²`, and
`A₊ + A₋ = 2 L S(R)` whatever `H` is. Only `a ≠ 0` is used; no sign is needed on `w`. As in
`integral_lengthFactor`, `A±` are signed; they are the one-sided tube areas when every `J_{k i}`
is positive on the range, for instance when `a > 0` and `|k i| ≤ a`. -/
theorem sum_integral_lengthFactor {ι : Type*} {a : ℝ} (ha : a ≠ 0) (s : Finset ι)
    (w k : ι → ℝ) (R : ℝ) :
    (∑ i ∈ s, w i * ∫ t in (0 : ℝ)..R, lengthFactor a (k i) t) =
        (∑ i ∈ s, w i) * sinhRadius a R +
          (∑ i ∈ s, w i * k i) * (Real.cosh (a * R) - 1) / a ^ 2 ∧
      (∑ i ∈ s, w i * ∫ t in (0 : ℝ)..R, lengthFactor a (k i) (-t)) =
        (∑ i ∈ s, w i) * sinhRadius a R -
          (∑ i ∈ s, w i * k i) * (Real.cosh (a * R) - 1) / a ^ 2 ∧
      (∑ i ∈ s, w i * ∫ t in (0 : ℝ)..R, lengthFactor a (k i) t) +
          (∑ i ∈ s, w i * ∫ t in (0 : ℝ)..R, lengthFactor a (k i) (-t)) =
        2 * (∑ i ∈ s, w i) * sinhRadius a R := by
  have h1 : ∀ i, (∫ t in (0 : ℝ)..R, lengthFactor a (k i) t) =
      sinhRadius a R + k i * (Real.cosh (a * R) - 1) / a ^ 2 :=
    fun i => (integral_lengthFactor ha (k i) R).1
  have h2 : ∀ i, (∫ t in (0 : ℝ)..R, lengthFactor a (k i) (-t)) =
      sinhRadius a R - k i * (Real.cosh (a * R) - 1) / a ^ 2 :=
    fun i => (integral_lengthFactor ha (k i) R).2
  have hp : (∑ i ∈ s, w i * ∫ t in (0 : ℝ)..R, lengthFactor a (k i) t) =
      (∑ i ∈ s, w i) * sinhRadius a R +
        (∑ i ∈ s, w i * k i) * (Real.cosh (a * R) - 1) / a ^ 2 := by
    simp_rw [h1]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hm : (∑ i ∈ s, w i * ∫ t in (0 : ℝ)..R, lengthFactor a (k i) (-t)) =
      (∑ i ∈ s, w i) * sinhRadius a R -
        (∑ i ∈ s, w i * k i) * (Real.cosh (a * R) - 1) / a ^ 2 := by
    simp_rw [h2]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  exact ⟨hp, hm, by rw [hp, hm]; ring⟩

/-- **Half-angle form of the rate.** For `x ≠ 0`, `(cosh x - 1) / sinh x = tanh (x / 2)`:
with `x = 2 y`, `cosh x - 1 = 2 sinh² y` and `sinh x = 2 sinh y cosh y`. -/
theorem cosh_sub_one_div_sinh {x : ℝ} (hx : x ≠ 0) :
    (Real.cosh x - 1) / Real.sinh x = Real.tanh (x / 2) := by
  obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by ring⟩
  have hy : y ≠ 0 := by rintro rfl; simp at hx
  have hsy : Real.sinh y ≠ 0 := fun h =>
    hy (Real.sinh_injective (by rw [h, Real.sinh_zero]))
  have hcy : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  rw [show 2 * y / 2 = y by ring, Real.cosh_two_mul, Real.sinh_two_mul,
    Real.tanh_eq_sinh_div_cosh, Real.cosh_sq,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hsy) hcy) hcy]
  ring

/-- For `x > 0`, `(cosh x - 1) / sinh x = (1 - e^{-x}) / (1 + e^{-x})`. -/
private lemma cosh_sub_one_div_sinh_eq_exp {x : ℝ} (hx : 0 < x) :
    (Real.cosh x - 1) / Real.sinh x = (1 - Real.exp (-x)) / (1 + Real.exp (-x)) := by
  have hs : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx).ne'
  have hd : 1 + Real.exp (-x) ≠ 0 := by positivity
  rw [div_eq_div_iff hs hd, Real.cosh_eq, Real.sinh_eq]
  linear_combination exp_mul_exp_neg x

/-- **The rate factor tends to one.** For `a > 0`, `(cosh (a R) - 1) / sinh (a R) → 1` as
`R → ∞`: for `R > 0` it equals `(1 - e^{-a R}) / (1 + e^{-a R})`, and `e^{-a R} → 0`. -/
theorem tendsto_cosh_sub_one_div_sinh {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun R => (Real.cosh (a * R) - 1) / Real.sinh (a * R)) Filter.atTop
      (nhds 1) := by
  have h0 : Filter.Tendsto (fun R => Real.exp (-(a * R))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop ha)
  have hlim : Filter.Tendsto (fun R => (1 - Real.exp (-(a * R))) / (1 + Real.exp (-(a * R))))
      Filter.atTop (nhds 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add h0) (by norm_num)
    rw [show ((1 : ℝ) - 0) / (1 + 0) = 1 by norm_num] at this
    exact this
  refine hlim.congr' ((Filter.eventually_gt_atTop 0).mono fun R hR => ?_)
  exact (cosh_sub_one_div_sinh_eq_exp (mul_pos ha hR)).symm

/-- **Area rates.** For `a > 0` and any `L`, `H`, the ratios of the signed one-sided integrals
`A±(R) = L S(R) ± H (cosh (a R) - 1) / a²` to `S(R) = sinh (a R) / a` tend to `L ± H / a`.
For `R > 0`, `A±(R) / S(R) = L ± (H / a) (cosh (a R) - 1) / sinh (a R)`, and the last factor
tends to `1` (`tendsto_cosh_sub_one_div_sinh`). -/
theorem tendsto_tube_rates {a : ℝ} (ha : 0 < a) (L H : ℝ) :
    Filter.Tendsto
        (fun R => (L * sinhRadius a R + H * (Real.cosh (a * R) - 1) / a ^ 2) / sinhRadius a R)
        Filter.atTop (nhds (L + H / a)) ∧
      Filter.Tendsto
        (fun R => (L * sinhRadius a R - H * (Real.cosh (a * R) - 1) / a ^ 2) / sinhRadius a R)
        Filter.atTop (nhds (L - H / a)) := by
  have hg := (tendsto_cosh_sub_one_div_sinh ha).const_mul (H / a)
  rw [mul_one] at hg
  constructor
  · refine ((tendsto_const_nhds (x := L)).add hg).congr'
      ((Filter.eventually_gt_atTop 0).mono fun R hR => ?_)
    have hv := mul_inv_cancel₀ (Real.sinh_pos_iff.mpr (mul_pos ha hR)).ne'
    simp only [sinhRadius]
    rw [eq_div_iff (div_ne_zero (Real.sinh_pos_iff.mpr (mul_pos ha hR)).ne' ha.ne')]
    linear_combination (H * (Real.cosh (a * R) - 1) * (a ^ 2)⁻¹) * hv
  · refine ((tendsto_const_nhds (x := L)).sub hg).congr'
      ((Filter.eventually_gt_atTop 0).mono fun R hR => ?_)
    have hv := mul_inv_cancel₀ (Real.sinh_pos_iff.mpr (mul_pos ha hR)).ne'
    simp only [sinhRadius]
    rw [eq_div_iff (div_ne_zero (Real.sinh_pos_iff.mpr (mul_pos ha hR)).ne' ha.ne')]
    linear_combination (-(H * (Real.cosh (a * R) - 1) * (a ^ 2)⁻¹)) * hv

/-- **The parallel family.** For `a ≠ 0`, the parallel length `L(t)` has derivative the
parallel total curvature `H(t)`, and `H(t)` has derivative `a² L(t)`. -/
theorem parallel_hasDerivAt {a : ℝ} (ha : a ≠ 0) (L H t : ℝ) :
    HasDerivAt (parallelLength a L H) (parallelCurvature a L H t) t ∧
      HasDerivAt (parallelCurvature a L H) (a ^ 2 * parallelLength a L H t) t := by
  have hc := hasDerivAt_cosh_mul a t
  have hs := hasDerivAt_sinh_mul a t
  constructor
  · refine ((hc.const_mul L).add (hs.const_mul (H / a))).congr_deriv ?_
    rw [parallelCurvature]
    linear_combination (H * Real.cosh (a * t)) * mul_inv_cancel₀ ha
  · refine ((hs.const_mul (a * L)).add (hc.const_mul H)).congr_deriv ?_
    rw [parallelLength]
    linear_combination (-(H * a * Real.sinh (a * t))) * mul_inv_cancel₀ ha

/-- `L(t) > 0` for all `t` when `a > 0` and `|H| < a L`:
`2 L(t) = (L + H / a) e^{a t} + (L - H / a) e^{-a t}` with both weights positive. -/
private lemma parallelLength_pos {a L H : ℝ} (ha : 0 < a) (hH : |H| < a * L) (t : ℝ) :
    0 < parallelLength a L H t := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hH
  have hp : 0 < L + H / a := by
    have : -L < H / a := by rw [lt_div_iff₀ ha]; linarith
    linarith
  have hm : 0 < L - H / a := by
    have : H / a < L := by rw [div_lt_iff₀ ha]; linarith
    linarith
  rw [parallelLength, Real.cosh_eq, Real.sinh_eq]
  nlinarith [mul_pos hp (Real.exp_pos (a * t)), mul_pos hm (Real.exp_pos (-(a * t)))]

/-- **Waist of the parallel family.** Let `a > 0` and `|H| < a L` (so `L > 0`). Then the
parallel total curvature `H(t)` has exactly one zero; there `tanh (a t) = -H / (a L)` and
the parallel length equals `√(L² - H² / a²)`, which is the minimum of `L(t)` over all `t`.
The key identity is `L(t)² - H(t)² / a² = L² - H² / a²`; uniqueness holds because
`H' = a² L(t) > 0`. The hypothesis `|H| < a L` is needed: for `a = L = H = 1`,
`H(t) = e^t > 0` has no zero. -/
theorem parallel_waist {a L H : ℝ} (ha : 0 < a) (hH : |H| < a * L) :
    (∃! t, parallelCurvature a L H t = 0) ∧
      (∀ t, parallelCurvature a L H t = 0 →
        Real.tanh (a * t) = -(H / (a * L)) ∧
          parallelLength a L H t = Real.sqrt (L ^ 2 - H ^ 2 / a ^ 2)) ∧
      ∀ t, Real.sqrt (L ^ 2 - H ^ 2 / a ^ 2) ≤ parallelLength a L H t := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hH
  have hu := mul_inv_cancel₀ ha.ne'
  have hpos : 0 < a * L + H := by linarith
  have hneg : 0 < a * L - H := by linarith
  have haL : 0 < a * L := by linarith
  -- the identity `L(t)² = L² - H² / a² + Q²`, `Q = L sinh + (H / a) cosh`
  have hId : ∀ t, parallelLength a L H t ^ 2 = L ^ 2 - H ^ 2 / a ^ 2 +
      (L * Real.sinh (a * t) + H * a⁻¹ * Real.cosh (a * t)) ^ 2 := by
    intro t
    rw [parallelLength]
    linear_combination (L ^ 2 - H ^ 2 / a ^ 2) * Real.cosh_sq (a * t)
  have hmono : StrictMono (parallelCurvature a L H) :=
    strictMono_of_hasDerivAt_pos (fun t => (parallel_hasDerivAt ha.ne' L H t).2)
      fun t => mul_pos (pow_pos ha 2) (parallelLength_pos ha hH t)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨q, hqdef⟩ : ∃ q, q = (a * L - H) / (a * L + H) := ⟨_, rfl⟩
    have hq : 0 < q := by rw [hqdef]; exact div_pos hneg hpos
    have hne : a * L + H ≠ 0 := hpos.ne'
    have hsum : a * (Real.log q / (2 * a)) + a * (Real.log q / (2 * a)) = Real.log q := by
      linear_combination Real.log q * hu
    have hE : (a * L + H) * (Real.exp (a * (Real.log q / (2 * a))) *
        Real.exp (a * (Real.log q / (2 * a)))) = a * L - H := by
      rw [← Real.exp_add, hsum, Real.exp_log hq, hqdef]; field_simp
    have hEF := exp_mul_exp_neg (a * (Real.log q / (2 * a)))
    have h0 : parallelCurvature a L H (Real.log q / (2 * a)) = 0 := by
      change a * L * Real.sinh _ + H * Real.cosh _ = 0
      rw [Real.cosh_eq, Real.sinh_eq]
      linear_combination (Real.exp (-(a * (Real.log q / (2 * a)))) / 2) * hE +
        (-((a * L + H) * Real.exp (a * (Real.log q / (2 * a))) / 2)) * hEF
    exact ⟨_, h0, fun t ht => hmono.injective (ht.trans h0.symm)⟩
  · intro t ht
    have ht' : a * L * Real.sinh (a * t) + H * Real.cosh (a * t) = 0 := ht
    refine ⟨?_, ?_⟩
    · rw [Real.tanh_eq_sinh_div_cosh, div_eq_iff (Real.cosh_pos _).ne']
      linear_combination (a * L)⁻¹ * ht' +
        (-Real.sinh (a * t)) * mul_inv_cancel₀ haL.ne'
    · have hLp := parallelLength_pos ha hH t
      rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos hLp]
      have hQ : L * Real.sinh (a * t) + H * a⁻¹ * Real.cosh (a * t) = 0 := by
        linear_combination a⁻¹ * ht' - (L * Real.sinh (a * t)) * hu
      have := hId t
      rw [hQ] at this
      linear_combination this
  · intro t
    have hLp := parallelLength_pos ha hH t
    rw [Real.sqrt_le_left hLp.le, hId t]
    nlinarith [sq_nonneg (L * Real.sinh (a * t) + H * a⁻¹ * Real.cosh (a * t))]

/-- **Parallel circles.** The circle `r = b` on the hyperbolic cylinder has length
`L = ℓ cosh (a b)` and total curvature `H = a ℓ sinh (a b)` (`ℓ` the period in `x`; this
identification is a remark, not proved here). Then `L ± H / a = ℓ e^{± a b}`,
`L² - H² / a² = ℓ²` (the waist `r = 0` has length `ℓ`), and its parallel at distance `t`
has length `ℓ cosh (a (b + t))`, the circle `r = b + t`. Uses `a ≠ 0`. -/
theorem parallel_circle {a : ℝ} (ha : a ≠ 0) (ℓ b : ℝ) :
    ℓ * Real.cosh (a * b) + a * ℓ * Real.sinh (a * b) / a = ℓ * Real.exp (a * b) ∧
      ℓ * Real.cosh (a * b) - a * ℓ * Real.sinh (a * b) / a = ℓ * Real.exp (-(a * b)) ∧
      (ℓ * Real.cosh (a * b)) ^ 2 - (a * ℓ * Real.sinh (a * b)) ^ 2 / a ^ 2 = ℓ ^ 2 ∧
      ∀ t, parallelLength a (ℓ * Real.cosh (a * b)) (a * ℓ * Real.sinh (a * b)) t =
        ℓ * Real.cosh (a * (b + t)) := by
  have hu := mul_inv_cancel₀ ha
  refine ⟨?_, ?_, ?_, fun t => ?_⟩
  · linear_combination ℓ * Real.cosh_add_sinh (a * b) + (ℓ * Real.sinh (a * b)) * hu
  · linear_combination ℓ * Real.cosh_sub_sinh (a * b) - (ℓ * Real.sinh (a * b)) * hu
  · linear_combination ℓ ^ 2 * Real.cosh_sq (a * b) +
      (-(ℓ ^ 2 * Real.sinh (a * b) ^ 2 * (a * a⁻¹ + 1))) * hu
  · rw [parallelLength, mul_add, Real.cosh_add]
    linear_combination (ℓ * Real.sinh (a * b) * Real.sinh (a * t)) * hu

/-- **Wave certificate, small data (`a = 1`).** In the model `dr² / (1 + r²) + (1 + r²) dx²`
of the hyperbolic cylinder (`r = sinh ρ`), the graph `r = z(x)` has geodesic curvature
`(z F + 3 z z'² / F - z'') / λ³` with `F = 1 + z²`, `λ = √(F + z'² / F)` (this formula is a
remark from the page, not proved here). If `|z| ≤ 2/5`, `|z'| ≤ 1/5`, `|z''| ≤ 1/5`, this
quantity has absolute value `< 1`: the numerator is at most
`(2/5)(29/25) + 3 (2/5)(1/25) + 1/5 = 0.712`, using `F ≥ 1`, and `λ ≥ 1`. -/
theorem wave_curvature_lt_one {z z' z'' : ℝ} (hz : |z| ≤ 2 / 5) (hz' : |z'| ≤ 1 / 5)
    (hz'' : |z''| ≤ 1 / 5) :
    |(z * (1 + z ^ 2) + 3 * z * z' ^ 2 / (1 + z ^ 2) - z'') /
        Real.sqrt (1 + z ^ 2 + z' ^ 2 / (1 + z ^ 2)) ^ 3| < 1 := by
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  obtain ⟨hz'1, hz'2⟩ := abs_le.mp hz'
  obtain ⟨hz''1, hz''2⟩ := abs_le.mp hz''
  have hF : 0 < 1 + z ^ 2 := by positivity
  have hzsq : z ^ 2 ≤ 4 / 25 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 / 5 - z) (by linarith : (0 : ℝ) ≤ 2 / 5 + z)]
  have hz'sq : z' ^ 2 ≤ 1 / 25 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 5 - z') (by linarith : (0 : ℝ) ≤ 1 / 5 + z')]
  have hw0 : 0 ≤ z' ^ 2 / (1 + z ^ 2) := by positivity
  have hw1 : z' ^ 2 / (1 + z ^ 2) ≤ 1 / 25 := by
    rw [div_le_iff₀ hF]; nlinarith [sq_nonneg z]
  have heq : 3 * z * z' ^ 2 / (1 + z ^ 2) = 3 * z * (z' ^ 2 / (1 + z ^ 2)) := by ring
  have hlam : 1 ≤ Real.sqrt (1 + z ^ 2 + z' ^ 2 / (1 + z ^ 2)) :=
    (Real.le_sqrt' one_pos).mpr (by nlinarith [sq_nonneg z])
  have hnum : |z * (1 + z ^ 2) + 3 * z * z' ^ 2 / (1 + z ^ 2) - z''| < 1 := by
    rw [heq, abs_lt]
    constructor
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 / 5 + z) hF.le,
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 / 5 + z) hw0]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 / 5 - z) hF.le,
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 / 5 - z) hw0]
  have hpow : 1 ≤ Real.sqrt (1 + z ^ 2 + z' ^ 2 / (1 + z ^ 2)) ^ 3 := one_le_pow₀ hlam
  have hpos : 0 < Real.sqrt (1 + z ^ 2 + z' ^ 2 / (1 + z ^ 2)) ^ 3 := by linarith
  rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
  linarith

/-- **Wave certificate, large second derivative (`a = 1`).** With `z' = 0` the curvature of
the graph `r = z(x)` in the model of `wave_curvature_lt_one` is `(z F - z'') / F^{3/2}`,
`F = 1 + z²` (a remark, not proved here). If `|z| ≤ 2/5`, `|z''| ≥ 9/5` and `z z'' ≤ 0`, it has
absolute value `> 1`: the sign condition gives `(z F - z'')² ≥ z''² ≥ 81/25`, while
`F³ ≤ (29/25)³ < 81/25`. -/
theorem one_lt_wave_curvature {z z'' : ℝ} (hz : |z| ≤ 2 / 5) (hz'' : 9 / 5 ≤ |z''|)
    (hzz : z * z'' ≤ 0) :
    1 < |(z * (1 + z ^ 2) - z'') / (1 + z ^ 2) ^ ((3 : ℝ) / 2)| := by
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  have hF : 0 < 1 + z ^ 2 := by positivity
  have hzsq : z ^ 2 ≤ 4 / 25 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 / 5 - z) (by linarith : (0 : ℝ) ≤ 2 / 5 + z)]
  have hP : 0 < (1 + z ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hF _
  have hP2 : ((1 + z ^ 2) ^ ((3 : ℝ) / 2)) ^ 2 = (1 + z ^ 2) ^ 3 := by
    rw [← Real.rpow_mul_natCast hF.le, show (3 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by
      norm_num, Real.rpow_natCast]
  have hz''sq : 81 / 25 ≤ z'' ^ 2 := by
    have h0 : (0 : ℝ) ≤ 9 / 5 := by norm_num
    nlinarith [sq_abs z'', mul_le_mul hz'' hz'' h0 (abs_nonneg z'')]
  have hF3 : (1 + z ^ 2) ^ 3 < 81 / 25 := by
    have h1 : 1 + z ^ 2 ≤ 29 / 25 := by linarith
    have h3 : (1 + z ^ 2) ^ 3 ≤ (29 / 25) ^ 3 := pow_le_pow_left₀ hF.le h1 3
    have h4 : ((29 : ℝ) / 25) ^ 3 < 81 / 25 := by norm_num
    linarith
  have hnum : (1 + z ^ 2) ^ 3 < (z * (1 + z ^ 2) - z'') ^ 2 := by
    have hcross : z * (1 + z ^ 2) * z'' ≤ 0 := by
      have := mul_nonneg_of_nonpos_of_nonpos hzz (by linarith : -(1 + z ^ 2) ≤ 0)
      linarith
    nlinarith [sq_nonneg (z * (1 + z ^ 2))]
  rw [← hP2] at hnum
  have habs := sq_lt_sq.mp hnum
  rw [abs_of_pos hP] at habs
  rw [abs_div, abs_of_pos hP, one_lt_div hP]
  exact habs

end RicciFlow.Analysis.HyperbolicCylinderTubes
