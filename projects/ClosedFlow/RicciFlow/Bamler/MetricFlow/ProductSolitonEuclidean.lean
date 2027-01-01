/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ProductSolitonEuclideanTwoPoint
import RicciFlow.Bamler.MetricFlow.EuclideanFlowSoliton

/-!
# The Euclidean product of two metric solitons need not be a metric flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023.
- **Proposition 3.45** (p. 1159) asserts that the Cartesian product of two metric solitons
  `(𝒳ⁱ, (μⁱ_t))` is again a metric soliton `(𝒳¹², (μ¹_t ⊗ μ²_t))`.
- **Definition 3.38 and Proposition 3.39** (p. 1157) define this product with the Euclidean
  distance `d¹²_t² = d¹_t² + d²_t²` and kernels `ν¹_{x₁;s} ⊗ ν²_{x₂;s}`, and assert that it is a
  metric flow.
- **Definition 3.1(6)** is the Gaussian regularization law, which every metric flow satisfies.
  It implies that heat evolution preserves Lipschitz constants (journal Proposition 3.12(b),
  `lipschitzWith_heat`).

This file refutes the Euclidean Proposition 3.45, and with it Proposition 3.39 over an interval
of times. The two metric solitons over `(-∞, 0)` are
- the two-point soliton `𝒯 = twoPointSoliton 20` of `ProductSolitonEuclideanTwoPoint.lean`, with
  slices `{0, 20√|t|}`, stay probability `p = (1 + √(t/s))/2` and its uniform potential;
- the Gaussian shrinker on the line, `euclideanFlow 1 (Iio 0)` with `gaussianShrinker 1`, whose
  kernels are `N(x, 2(t - s))` (`EuclideanFlowSoliton.lean`).

At `s = -4`, `t = -1` the slices of `𝒯` are `{0, 40}` and `{0, 20}`, `p = 3/4`, and the line
kernels are `N(x, 6)`.

**The test function.** On the product slice at time `s` put `u(y₁, y₂) = a(y₁) + g(y₂)`, where
- `g(w) = (3/5) w + (2/5) r(w)` with the clipped ramp `r(w) = clip(w, 2, 32) - 2 ∈ [0, 30]`
  (`testProfile`, `clipRamp`);
- `a` takes values in `[0, 20]`, and two points where `a` differs are at least `40` apart. For
  `𝒯` it is `a = 20 · 1_{y = 40}` (`twoPointJump`).

It is 1-Lipschitz for the Euclidean product distance (`lipschitzWith_productTestFunction`), by
the 30-40-50 triangle: `u + 20 ≤ √(40² + u²)` for `u ≤ 30`, and
`(3/5) u + 32 ≤ √(40² + u²)` for `u ≥ 30`.

**The evolution.** Elementary bounds using only the Gaussian mean and variance
(`testProfile_le`, `le_testProfile`) give `E g(N(34, 6)) - E g(N(0, 6)) ≥ 32.1 - 0.3 = 31.8`.
For `𝒯` the jump evolves to values differing by `(2p - 1) · 20 = 10` at the two points of
`{0, 20}`. So the evolution of `u` differs by at least `41.8` at `(0, 0)` and `(20, 34)`, which
are `√1556 < 39.45` apart. Every metric flow preserves Lipschitz constants, so the product kernels
violate the Gaussian law.

**Main results.**
- `not_lipschitzWith_integral_productKernel_euclideanFlow`: for any metric flow `F` with the
  two-point features above at two times `3` apart, the Euclidean product kernels of `F` and the
  Euclidean line flow do not preserve the Lipschitz constant of the test function.
  `not_restrictedGaussianLaw_productKernel_euclideanFlow` and
  `not_gaussianRegularizationLaw_productKernel_euclideanFlow` are the resulting violations of the
  restricted law of journal Lemma 3.3 and of the full law of Definition 3.1(6).
- `exists_isMetricSoliton_not_gaussianRegularizationLaw_productKernel`: **refutation of the
  Euclidean Proposition 3.45**: two metric solitons whose Euclidean Cartesian product is not a
  metric flow. `exists_isMetricSoliton_not_restrictedGaussianLaw_productKernel` is the form with
  the restricted law.
- `exists_not_gaussianRegularizationLaw_productKernel_euclideanFlow`,
  `exists_not_gaussianRegularizationLaw_productKernel_Icc`: **Proposition 3.39 fails over
  intervals of times**, `(-∞, 0)` and `[-4, -1]`, with the Euclidean flow on the line as one
  factor. The earlier refutation (`ProductGaussianCounterexample.lean`) used the time set
  `{0, 1}`. `not_gaussianRegularizationLaw_productKernel_restrict_euclideanFlow` covers every time
  set `J ⊆ (-∞, 0)` containing `-4` and `-1`.

The `ℓ¹` product of metric solitons is a metric soliton (`ProductSolitonL1.lean`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow.ProductSolitonEuclidean

open ProductCounterexample

/-! ### The clipped profile -/

/-- The clipped ramp `r(w) = clip(w, 2, 32) - 2`, with values in `[0, 30]`. -/
def clipRamp (w : ℝ) : ℝ := min (max w 2) 32 - 2

/-- The clipped ramp is nonnegative. -/
theorem clipRamp_nonneg (w : ℝ) : 0 ≤ clipRamp w := by
  have h : (2 : ℝ) ≤ min (max w 2) 32 := le_min (le_max_right w 2) (by norm_num)
  unfold clipRamp
  linarith

/-- The clipped ramp is at most `30`. -/
theorem clipRamp_le (w : ℝ) : clipRamp w ≤ 30 := by
  have h := min_le_right (max w 2) (32 : ℝ)
  unfold clipRamp
  linarith

/-- The clipped ramp is 1-Lipschitz. -/
theorem abs_clipRamp_sub_le (w w' : ℝ) : |clipRamp w - clipRamp w'| ≤ |w - w'| := by
  have h1 := le_abs_self (w - w')
  have h2 := neg_abs_le (w - w')
  rw [abs_le]
  unfold clipRamp
  simp only [min_def, max_def]
  constructor <;> split_ifs <;> linarith

/-- The test profile `g(w) = (3/5) w + (2/5) r(w)`: slope `1` on `[2, 32]` and `3/5` outside. -/
def testProfile (w : ℝ) : ℝ := 3 / 5 * w + 2 / 5 * clipRamp w

/-- The test profile is continuous. -/
theorem continuous_testProfile : Continuous testProfile := by
  unfold testProfile clipRamp
  fun_prop

/-- Increments of the test profile: `|g(w) - g(w')| ≤ (3/5)|w - w'| + (2/5)|r(w) - r(w')|`. -/
theorem abs_testProfile_sub_le (w w' : ℝ) :
    |testProfile w - testProfile w'| ≤ 3 / 5 * |w - w'| + 2 / 5 * |clipRamp w - clipRamp w'| := by
  have h : testProfile w - testProfile w' =
      3 / 5 * (w - w') + 2 / 5 * (clipRamp w - clipRamp w') := by
    unfold testProfile
    ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5),
    abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]

/-- The test profile is 1-Lipschitz. -/
theorem lipschitzWith_testProfile : LipschitzWith 1 testProfile := by
  apply LipschitzWith.of_dist_le_mul
  intro w w'
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  have := abs_testProfile_sub_le w w'
  have := abs_clipRamp_sub_le w w'
  linarith

/-- **The 30-40-50 inequality.** A jump of size at most `20` across a gap of `40` combines with
the test profile into a 1-Lipschitz function for the Euclidean distance:
`|A + g(w) - g(w')| ≤ √(40² + (w - w')²)` whenever `|A| ≤ 20`. -/
theorem abs_add_testProfile_sub_le {A : ℝ} (hA : |A| ≤ 20) (w w' : ℝ) :
    |A + (testProfile w - testProfile w')| ≤ Real.sqrt (40 ^ 2 + (w - w') ^ 2) := by
  set d := |w - w'| with hd
  set m := |clipRamp w - clipRamp w'| with hm
  have hd0 : 0 ≤ d := abs_nonneg _
  have hm0 : 0 ≤ m := abs_nonneg _
  have hmd : m ≤ d := abs_clipRamp_sub_le w w'
  have hm30 : m ≤ 30 := by
    rw [hm, abs_le]
    constructor <;> linarith [clipRamp_nonneg w, clipRamp_nonneg w', clipRamp_le w, clipRamp_le w']
  have hg := abs_testProfile_sub_le w w'
  have hsum : |A + (testProfile w - testProfile w')| ≤ 20 + 3 / 5 * d + 2 / 5 * m :=
    (abs_add_le _ _).trans (by linarith)
  have hsq : (w - w') ^ 2 = d ^ 2 := (sq_abs _).symm
  rw [hsq]
  have h0 : 0 ≤ 20 + 3 / 5 * d + 2 / 5 * m := by positivity
  have hkey : (20 + 3 / 5 * d + 2 / 5 * m) ^ 2 ≤ 40 ^ 2 + d ^ 2 := by
    rcases le_total d 30 with h30 | h30
    · have h := pow_le_pow_left₀ h0 (show 20 + 3 / 5 * d + 2 / 5 * m ≤ 20 + d by linarith) 2
      nlinarith
    · have h := pow_le_pow_left₀ h0
        (show 20 + 3 / 5 * d + 2 / 5 * m ≤ 32 + 3 / 5 * d by linarith) 2
      nlinarith [sq_nonneg (d - 30)]
  apply Real.abs_le_sqrt
  calc (A + (testProfile w - testProfile w')) ^ 2
      = |A + (testProfile w - testProfile w')| ^ 2 := (sq_abs _).symm
    _ ≤ (20 + 3 / 5 * d + 2 / 5 * m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsum 2
    _ ≤ 40 ^ 2 + d ^ 2 := hkey

/-- **Upper quadratic bound** for the test profile, used at the center `0`:
`g(w) ≤ (3/5) w + w²/20`, from `r(w) ≤ (w - 2)₊ ≤ w²/8`. -/
theorem testProfile_le (w : ℝ) : testProfile w ≤ 3 / 5 * w + w ^ 2 / 20 := by
  unfold testProfile clipRamp
  simp only [min_def, max_def]
  split_ifs <;> nlinarith [sq_nonneg (w - 4)]

/-- **Lower quadratic bound** for the test profile, used at the center `34`:
`(3/5) w + 12 - (w - 34)²/20 ≤ g(w)`, from `r(w) ≥ 30 - (32 - w)₊ ≥ 30 - (w - 34)²/8`. -/
theorem le_testProfile (w : ℝ) : 3 / 5 * w + 12 - (w - 34) ^ 2 / 20 ≤ testProfile w := by
  unfold testProfile clipRamp
  simp only [min_def, max_def]
  split_ifs <;> nlinarith [sq_nonneg (w - 30)]

/-! ### Gaussian expectations of the test profile -/

/-- The test profile is integrable against every real Gaussian. -/
theorem integrable_testProfile (m : ℝ) (v : ℝ≥0) : Integrable testProfile (gaussianReal m v) := by
  have hid : Integrable (fun w : ℝ => w) (gaussianReal m v) :=
    (memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl
  have hr : Integrable clipRamp (gaussianReal m v) := by
    have hc : Continuous clipRamp := by
      unfold clipRamp
      fun_prop
    refine Integrable.of_bound hc.aestronglyMeasurable 30 (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (clipRamp_nonneg w)]
    exact clipRamp_le w
  exact (hid.const_mul (3 / 5)).add (hr.const_mul (2 / 5))

/-- Quadratic polynomials are integrable against every real Gaussian. -/
theorem integrable_quadratic_gaussianReal (m α β γ : ℝ) (v : ℝ≥0) :
    Integrable (fun w => α * w + β + γ * (w - m) ^ 2) (gaussianReal m v) := by
  have hid : Integrable (fun w : ℝ => w) (gaussianReal m v) :=
    (memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl
  have hsq : Integrable (fun w : ℝ => (w - m) ^ 2) (gaussianReal m v) :=
    ((memLp_id_gaussianReal' 2 (by norm_num)).sub (memLp_const m)).integrable_sq
  exact ((hid.const_mul α).add (integrable_const β)).add (hsq.const_mul γ)

/-- Integrals of quadratic polynomials against a real Gaussian:
`E[α w + β + γ (w - m)²] = α m + β + γ v` for `w ~ N(m, v)`. -/
theorem integral_quadratic_gaussianReal (m α β γ : ℝ) (v : ℝ≥0) :
    ∫ w, (α * w + β + γ * (w - m) ^ 2) ∂gaussianReal m v = α * m + β + γ * v := by
  have h1 : Integrable (fun w : ℝ => α * w) (gaussianReal m v) := by
    simpa using integrable_quadratic_gaussianReal m α 0 0 v
  have h3 : Integrable (fun w : ℝ => γ * (w - m) ^ 2) (gaussianReal m v) := by
    simpa using integrable_quadratic_gaussianReal m 0 0 γ v
  have h2 : Integrable (fun w : ℝ => α * w + β) (gaussianReal m v) := h1.add (integrable_const β)
  have hvar : ∫ w, (w - m) ^ 2 ∂gaussianReal m v = v := by
    have h := variance_fun_id_gaussianReal (μ := m) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
    exact h
  rw [integral_add h2 h3, integral_add h1 (integrable_const β), integral_const_mul,
    integral_const_mul, integral_id_gaussianReal, hvar, integral_const]
  simp

/-- At the center `0`: `E g(N(0, v)) ≤ v/20`. -/
theorem integral_testProfile_gaussianReal_zero_le (v : ℝ≥0) :
    ∫ w, testProfile w ∂gaussianReal 0 v ≤ v / 20 := by
  have hle : ∫ w, testProfile w ∂gaussianReal 0 v ≤
      ∫ w, (3 / 5 * w + 0 + 1 / 20 * (w - 0) ^ 2) ∂gaussianReal 0 v := by
    refine integral_mono (integrable_testProfile 0 v)
      (integrable_quadratic_gaussianReal 0 _ _ _ v) fun w => ?_
    have := testProfile_le w
    simp only [sub_zero, add_zero]
    linarith
  rw [integral_quadratic_gaussianReal] at hle
  linarith

/-- At the center `34`: `(3/5) · 34 + 12 - v/20 ≤ E g(N(34, v))`. -/
theorem le_integral_testProfile_gaussianReal_thirtyFour (v : ℝ≥0) :
    3 / 5 * 34 + 12 - v / 20 ≤ ∫ w, testProfile w ∂gaussianReal 34 v := by
  have hle : ∫ w, (3 / 5 * w + 12 + -(1 / 20) * (w - 34) ^ 2) ∂gaussianReal 34 v ≤
      ∫ w, testProfile w ∂gaussianReal 34 v := by
    refine integral_mono (integrable_quadratic_gaussianReal 34 _ _ _ v)
      (integrable_testProfile 34 v) fun w => ?_
    have := le_testProfile w
    dsimp only
    linarith
  rw [integral_quadratic_gaussianReal] at hle
  linarith

/-! ### The line coordinate of the Euclidean heat measures -/

/-- The coordinate of a point of `EuclideanSpace ℝ (Fin 1)` is measurable. -/
theorem measurable_apply_zero : Measurable fun w : EuclideanSpace ℝ (Fin 1) => w 0 := by
  fun_prop

/-- Distances on `EuclideanSpace ℝ (Fin 1)` are coordinate differences. -/
theorem dist_eq_abs_apply_zero (w w' : EuclideanSpace ℝ (Fin 1)) : dist w w' = |w 0 - w' 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq (abs_nonneg _)]

/-- The coordinate of the Euclidean heat measure `N(x, 2τ)` on the line is `N(x₀, 2τ)`. -/
theorem map_apply_zero_gaussianHeatMeasure (τ : ℝ≥0) (x : EuclideanSpace ℝ (Fin 1)) :
    (gaussianHeatMeasure τ x).map (fun w => w 0) = gaussianReal (x 0) (2 * τ) := by
  rw [gaussianHeatMeasure_eq_map_pi, Measure.map_map measurable_apply_zero (by fun_prop)]
  exact (measurePreserving_eval (fun i : Fin 1 => gaussianReal (x i) (2 * τ)) 0).map_eq

/-- Integrals of functions of the coordinate against a Euclidean heat measure on the line. -/
theorem integral_comp_apply_zero_gaussianHeatMeasure (τ : ℝ≥0) (x : EuclideanSpace ℝ (Fin 1))
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ w, φ (w 0) ∂gaussianHeatMeasure τ x = ∫ r, φ r ∂gaussianReal (x 0) (2 * τ) := by
  rw [← map_apply_zero_gaussianHeatMeasure,
    integral_map measurable_apply_zero.aemeasurable hφ.aestronglyMeasurable]

/-- The test profile of the coordinate is integrable against the Euclidean heat measures. -/
theorem integrable_testProfile_apply_zero_gaussianHeatMeasure (τ : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Integrable (fun w : EuclideanSpace ℝ (Fin 1) => testProfile (w 0))
      (gaussianHeatMeasure τ x) := by
  have h := integrable_testProfile (x 0) (2 * τ)
  rw [← map_apply_zero_gaussianHeatMeasure] at h
  exact h.comp_measurable measurable_apply_zero

/-! ### The test function on the product slice -/

variable {I : Set ℝ}

/-- The coordinate of a point of a slice of the Euclidean line flow `euclideanFlow 1 I`. -/
def lineCoord {t : I} (w : (euclideanFlow 1 I).Slice t) : ℝ :=
  (show EuclideanSpace ℝ (Fin 1) from w) 0

/-- Distances on the slices of the Euclidean line flow are coordinate differences. -/
theorem dist_euclideanFlow_one {t : I} (w w' : (euclideanFlow 1 I).Slice t) :
    dist w w' = |lineCoord w - lineCoord w'| :=
  dist_eq_abs_apply_zero w w'

/-- **The test function** `u(y₁, y₂) = a(y₁) + g(y₂)` on the Euclidean product slice of a metric
flow `F` and the Euclidean line flow, with the test profile `g` of the line coordinate. -/
def productTestFunction (F : MetricFlow.{0} I) {s : I} (a : F.Slice s → ℝ)
    (y : ProductSlice F (euclideanFlow 1 I) s) : ℝ :=
  a y.fst + testProfile (lineCoord y.snd)

/-- **The test function is 1-Lipschitz** for the Euclidean product distance, provided `a` takes
values in `[0, 20]` and any two points where `a` differs are at least `40` apart. -/
theorem lipschitzWith_productTestFunction (F : MetricFlow.{0} I) {s : I} {a : F.Slice s → ℝ}
    (ha : ∀ y, a y ∈ Icc (0 : ℝ) 20) (hsep : ∀ y y', a y ≠ a y' → 40 ≤ dist y y') :
    LipschitzWith 1 (productTestFunction F a) := by
  apply LipschitzWith.of_dist_le_mul
  intro y y'
  rw [NNReal.coe_one, one_mul, dist_productSlice_eq_sqrt, dist_euclideanFlow_one, sq_abs,
    Real.dist_eq]
  have he : productTestFunction F a y - productTestFunction F a y' =
      (a y.fst - a y'.fst) +
        (testProfile (lineCoord y.snd) - testProfile (lineCoord y'.snd)) := by
    unfold productTestFunction
    ring
  rw [he]
  by_cases h : a y.fst = a y'.fst
  · rw [h, sub_self, zero_add]
    calc _ ≤ |lineCoord y.snd - lineCoord y'.snd| := by
          have := lipschitzWith_testProfile.dist_le_mul (lineCoord y.snd) (lineCoord y'.snd)
          rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at this
      _ = Real.sqrt ((lineCoord y.snd - lineCoord y'.snd) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  · have hd := hsep _ _ h
    have hA : |a y.fst - a y'.fst| ≤ 20 := by
      rw [abs_le]
      constructor <;> linarith [(ha y.fst).1, (ha y.fst).2, (ha y'.fst).1, (ha y'.fst).2]
    refine (abs_add_testProfile_sub_le hA _ _).trans (Real.sqrt_le_sqrt ?_)
    have : (40 : ℝ) ^ 2 ≤ dist y.fst y'.fst ^ 2 := pow_le_pow_left₀ (by norm_num) hd 2
    linarith

/-- A measurable function with values in `[0, 20]` is integrable against every probability
measure. -/
private theorem integrable_of_mem_Icc {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {a : X → ℝ} (hma : Measurable a) (ha : ∀ y, a y ∈ Icc (0 : ℝ) 20) :
    Integrable a μ :=
  Integrable.of_bound hma.aestronglyMeasurable 20 (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (ha y).1]
    exact (ha y).2)

/-- The test function is integrable against every product kernel row. -/
theorem integrable_productTestFunction (F : MetricFlow.{0} I) {s t : I} (hst : s ≤ t)
    {a : F.Slice s → ℝ} (hma : Measurable a) (ha : ∀ y, a y ∈ Icc (0 : ℝ) 20)
    (x : ProductSlice F (euclideanFlow 1 I) t) :
    Integrable (productTestFunction F a) (productKernel F (euclideanFlow 1 I) s t hst x) := by
  have hb : Integrable (fun w : (euclideanFlow 1 I).Slice s => testProfile (lineCoord w))
      ((euclideanFlow 1 I).kernel s t hst x.snd) :=
    integrable_testProfile_apply_zero_gaussianHeatMeasure _ _
  exact integrable_productKernel_add F (euclideanFlow 1 I) hst x (integrable_of_mem_Icc hma ha) hb

/-- **The evolved test function.** Its value at `x = (x₁, x₂)` is `∫ a dν_{x₁;s}` plus the
Gaussian expectation `E g(N(x₂, 2(t - s)))`. -/
theorem integral_productTestFunction (F : MetricFlow.{0} I) {s t : I} (hst : s ≤ t)
    {a : F.Slice s → ℝ} (hma : Measurable a) (ha : ∀ y, a y ∈ Icc (0 : ℝ) 20)
    (x : ProductSlice F (euclideanFlow 1 I) t) :
    ∫ y, productTestFunction F a y ∂productKernel F (euclideanFlow 1 I) s t hst x =
      (∫ y, a y ∂F.kernel s t hst x.fst) +
        ∫ r, testProfile r ∂gaussianReal (lineCoord x.snd) (2 * Real.toNNReal ((t : ℝ) - s)) := by
  have hb : Integrable (fun w : (euclideanFlow 1 I).Slice s => testProfile (lineCoord w))
      ((euclideanFlow 1 I).kernel s t hst x.snd) :=
    integrable_testProfile_apply_zero_gaussianHeatMeasure _ _
  unfold productTestFunction
  rw [integral_productKernel_add F (euclideanFlow 1 I) hst x (integrable_of_mem_Icc hma ha) hb]
  congr 1
  exact integral_comp_apply_zero_gaussianHeatMeasure _ _ continuous_testProfile

/-! ### The violation -/

/-- **The product kernels do not preserve Lipschitz constants.** Let `F` be a metric flow, let
`s ≤ t` be times with `t - s = 3`, and let `a` be a measurable function on the time-`s` slice of
`F` with values in `[0, 20]`. Suppose two time-`t` points `x₀, x₁` of `F` at distance at most
`20` satisfy `∫ a dν_{x₁;s} - ∫ a dν_{x₀;s} ≥ 10`. Then the evolution of the test function
`u(y₁, y₂) = a(y₁) + g(y₂)` under the Euclidean product kernels of `F` and the Euclidean line flow
is not 1-Lipschitz: its values at `(x₀, 0)` and `(x₁, 34)` differ by at least `41.8`, while these
points are at most `√1556 < 39.45` apart. -/
theorem not_lipschitzWith_integral_productKernel_euclideanFlow (F : MetricFlow.{0} I) {s t : I}
    (hst : s ≤ t) (hts : (t : ℝ) - s = 3) {a : F.Slice s → ℝ} (hma : Measurable a)
    (ha : ∀ y, a y ∈ Icc (0 : ℝ) 20) {x₀ x₁ : F.Slice t} (hx : dist x₀ x₁ ≤ 20)
    (hgap : 10 ≤ (∫ y, a y ∂F.kernel s t hst x₁) - ∫ y, a y ∂F.kernel s t hst x₀) :
    ¬ LipschitzWith 1
      (fun x => ∫ y, productTestFunction F a y ∂productKernel F (euclideanFlow 1 I) s t hst x) := by
  intro hL
  let z₀ : (euclideanFlow 1 I).Slice t :=
    (WithLp.toLp 2 (fun _ => (0 : ℝ)) : EuclideanSpace ℝ (Fin 1))
  let z₁ : (euclideanFlow 1 I).Slice t :=
    (WithLp.toLp 2 (fun _ => (34 : ℝ)) : EuclideanSpace ℝ (Fin 1))
  let X₀ : ProductSlice F (euclideanFlow 1 I) t := WithLp.toLp 2 (x₀, z₀)
  let X₁ : ProductSlice F (euclideanFlow 1 I) t := WithLp.toLp 2 (x₁, z₁)
  set v : ℝ≥0 := 2 * Real.toNNReal ((t : ℝ) - s) with hv_def
  have hv : (v : ℝ) = 6 := by
    rw [hv_def, NNReal.coe_mul, Real.coe_toNNReal _ (by rw [hts]; norm_num), hts]
    norm_num
  have h0 : ∫ y, productTestFunction F a y ∂productKernel F (euclideanFlow 1 I) s t hst X₀ =
      (∫ y, a y ∂F.kernel s t hst x₀) + ∫ r, testProfile r ∂gaussianReal 0 v :=
    integral_productTestFunction F hst hma ha X₀
  have h1 : ∫ y, productTestFunction F a y ∂productKernel F (euclideanFlow 1 I) s t hst X₁ =
      (∫ y, a y ∂F.kernel s t hst x₁) + ∫ r, testProfile r ∂gaussianReal 34 v :=
    integral_productTestFunction F hst hma ha X₁
  have hb0 := integral_testProfile_gaussianReal_zero_le v
  have hb1 := le_integral_testProfile_gaussianReal_thirtyFour v
  rw [hv] at hb0 hb1
  have hd : dist X₀ X₁ = Real.sqrt (dist x₀ x₁ ^ 2 + 34 ^ 2) := by
    rw [dist_productSlice_eq_sqrt]
    have h34 : dist z₀ z₁ = 34 := by
      rw [dist_euclideanFlow_one]
      change |(0 : ℝ) - 34| = 34
      norm_num
    change Real.sqrt (dist x₀ x₁ ^ 2 + dist z₀ z₁ ^ 2) = _
    rw [h34]
  have hsqrt : Real.sqrt (dist x₀ x₁ ^ 2 + 34 ^ 2) < 209 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have := pow_le_pow_left₀ dist_nonneg hx 2
    nlinarith
  have hlip := hL.dist_le_mul X₀ X₁
  rw [NNReal.coe_one, one_mul, Real.dist_eq, h0, h1, hd] at hlip
  have habs := neg_le_abs ((∫ y, a y ∂F.kernel s t hst x₀) + ∫ r, testProfile r ∂gaussianReal 0 v -
    ((∫ y, a y ∂F.kernel s t hst x₁) + ∫ r, testProfile r ∂gaussianReal 34 v))
  linarith [habs.trans_lt (hlip.trans_lt hsqrt)]

/-- **The product kernels violate the restricted Gaussian law** of journal Lemma 3.3, under the
hypotheses of `not_lipschitzWith_integral_productKernel_euclideanFlow`, provided any two time-`s`
points where `a` differs are at least `40` apart. Every metric flow preserves Lipschitz constants
(journal Proposition 3.12(b)), and the test function is 1-Lipschitz. -/
theorem not_restrictedGaussianLaw_productKernel_euclideanFlow (F : MetricFlow.{0} I) {s t : I}
    (hst : s ≤ t) (hts : (t : ℝ) - s = 3) {a : F.Slice s → ℝ} (hma : Measurable a)
    (ha : ∀ y, a y ∈ Icc (0 : ℝ) 20) (hsep : ∀ y y', a y ≠ a y' → 40 ≤ dist y y')
    {x₀ x₁ : F.Slice t} (hx : dist x₀ x₁ ≤ 20)
    (hgap : 10 ≤ (∫ y, a y ∂F.kernel s t hst x₁) - ∫ y, a y ∂F.kernel s t hst x₀) :
    ¬ RestrictedGaussianLaw (productKernel F (euclideanFlow 1 I)) := fun h =>
  not_lipschitzWith_integral_productKernel_euclideanFlow F hst hts hma ha hx hgap
    (lipschitzWith_productKernel_of_restrictedGaussianLaw F (euclideanFlow 1 I) h s t hst _
      (lipschitzWith_productTestFunction F ha hsep) (integrable_productTestFunction F hst hma ha))

/-- **The product kernels violate the Gaussian regularization law** of journal
Definition 3.1(6), under the hypotheses of `not_restrictedGaussianLaw_productKernel_euclideanFlow`.
So the Euclidean product of `F` and the Euclidean line flow is not a metric flow. -/
theorem not_gaussianRegularizationLaw_productKernel_euclideanFlow (F : MetricFlow.{0} I)
    {s t : I} (hst : s ≤ t) (hts : (t : ℝ) - s = 3) {a : F.Slice s → ℝ} (hma : Measurable a)
    (ha : ∀ y, a y ∈ Icc (0 : ℝ) 20) (hsep : ∀ y y', a y ≠ a y' → 40 ≤ dist y y')
    {x₀ x₁ : F.Slice t} (hx : dist x₀ x₁ ≤ 20)
    (hgap : 10 ≤ (∫ y, a y ∂F.kernel s t hst x₁) - ∫ y, a y ∂F.kernel s t hst x₀) :
    ¬ GaussianRegularizationLaw (productKernel F (euclideanFlow 1 I)) := fun h =>
  not_restrictedGaussianLaw_productKernel_euclideanFlow F hst hts hma ha hsep hx hgap h.restricted

/-! ### The two-point soliton times the Gaussian shrinker -/

/-- The time `s = -4`. -/
def timeNegFour : Iio (0 : ℝ) := ⟨-4, by norm_num⟩

/-- The time `t = -1`. -/
def timeNegOne : Iio (0 : ℝ) := ⟨-1, by norm_num⟩

/-- The time `-4` precedes the time `-1`. -/
theorem timeNegFour_le_timeNegOne : timeNegFour ≤ timeNegOne := by
  change (-4 : ℝ) ≤ -1
  norm_num

/-- The two times are `3` apart. -/
theorem timeNegOne_sub_timeNegFour : (timeNegOne : ℝ) - timeNegFour = 3 := by
  change (-1 : ℝ) - -4 = 3
  norm_num

/-- The jump `a = 20 · 1_{y = 40}` on the time-`(-4)` slice `{0, 40}` of the two-point soliton
`𝒯 = twoPointSoliton 20`. -/
def twoPointJump (y : (twoPointSoliton 20 twentyFour_le_twenty_sq).Slice timeNegFour) : ℝ :=
  if ((show TwoPointSlice (twoPointSolitonScale 20 timeNegFour) from y) : ℝ) = 0 then 0 else 20

/-- The jump vanishes at the point `0`. -/
theorem twoPointJump_zero :
    twoPointJump (twoPointSolitonZero 20 twentyFour_le_twenty_sq timeNegFour) = 0 := by
  simp [twoPointJump, twoPointSolitonZero, TwoPointSlice.zero]

/-- The jump is `20` at the point `40`. -/
theorem twoPointJump_top :
    twoPointJump (twoPointSolitonTop 20 twentyFour_le_twenty_sq timeNegFour) = 20 := by
  have h : twoPointSolitonScale 20 (timeNegFour : ℝ) ≠ 0 := by
    change twoPointSolitonScale 20 (-4) ≠ 0
    rw [twoPointSolitonScale_twenty_neg_four]
    norm_num
  simp [twoPointJump, twoPointSolitonTop, TwoPointSlice.top, h]

/-- The jump is measurable: the slice is finite. -/
theorem measurable_twoPointJump : Measurable twoPointJump := by
  have : Countable ((twoPointSoliton 20 twentyFour_le_twenty_sq).Slice timeNegFour) :=
    (inferInstance : Countable (TwoPointSlice (twoPointSolitonScale 20 timeNegFour)))
  have : MeasurableSingletonClass
      ((twoPointSoliton 20 twentyFour_le_twenty_sq).Slice timeNegFour) :=
    (inferInstance : MeasurableSingletonClass (TwoPointSlice (twoPointSolitonScale 20 timeNegFour)))
  exact measurable_of_countable _

/-- The jump takes values in `[0, 20]`. -/
theorem twoPointJump_mem (y : (twoPointSoliton 20 twentyFour_le_twenty_sq).Slice timeNegFour) :
    twoPointJump y ∈ Icc (0 : ℝ) 20 := by
  unfold twoPointJump
  split_ifs <;> norm_num

/-- Two points of the time-`(-4)` slice where the jump differs are `40` apart. -/
theorem forty_le_dist_of_twoPointJump_ne
    (y y' : (twoPointSoliton 20 twentyFour_le_twenty_sq).Slice timeNegFour)
    (h : twoPointJump y ≠ twoPointJump y') : 40 ≤ dist y y' := by
  have hd : dist (twoPointSolitonZero 20 twentyFour_le_twenty_sq timeNegFour)
      (twoPointSolitonTop 20 twentyFour_le_twenty_sq timeNegFour) = 40 := by
    rw [dist_twoPointSolitonZero_top]
    change |(20 : ℝ)| * Real.sqrt (-(-4)) = 40
    rw [neg_neg, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rcases twoPointSoliton_eq_zero_or_eq_top y with rfl | rfl <;>
    rcases twoPointSoliton_eq_zero_or_eq_top y' with rfl | rfl
  · exact absurd rfl h
  · exact hd.ge
  · rw [dist_comm]
    exact hd.ge
  · exact absurd rfl h

/-- The two points of the time-`(-1)` slice `{0, 20}` are `20` apart. -/
theorem dist_twoPointSolitonZero_top_timeNegOne :
    dist (twoPointSolitonZero 20 twentyFour_le_twenty_sq timeNegOne)
      (twoPointSolitonTop 20 twentyFour_le_twenty_sq timeNegOne) = 20 := by
  rw [dist_twoPointSolitonZero_top]
  change |(20 : ℝ)| * Real.sqrt (-(-1)) = 20
  rw [neg_neg, Real.sqrt_one]
  norm_num

/-- **The two-point gap.** The jump evolves from time `-4` to time `-1` to values differing by
`(2p - 1) · 20 = 10` at the two points, where `p = 3/4` is the stay probability. -/
theorem integral_twoPointJump_top_sub_zero :
    (∫ y, twoPointJump y ∂(twoPointSoliton 20 twentyFour_le_twenty_sq).kernel timeNegFour
        timeNegOne timeNegFour_le_timeNegOne
        (twoPointSolitonTop 20 twentyFour_le_twenty_sq timeNegOne)) -
      ∫ y, twoPointJump y ∂(twoPointSoliton 20 twentyFour_le_twenty_sq).kernel timeNegFour
        timeNegOne timeNegFour_le_timeNegOne
        (twoPointSolitonZero 20 twentyFour_le_twenty_sq timeNegOne) = 10 := by
  have hp : twoPointSolitonStay (timeNegFour : ℝ) timeNegOne = 3 / 4 :=
    twoPointSolitonStay_neg_four_neg_one
  rw [integral_twoPointSoliton_top, integral_twoPointSoliton_zero, twoPointJump_zero,
    twoPointJump_top, hp]
  norm_num

/-- **Refutation of the Euclidean Proposition 3.45, restricted law.** The Euclidean product
kernels of the two-point soliton `𝒯 = twoPointSoliton 20` and the Gaussian shrinker on the line
violate the restricted Gaussian law of journal Lemma 3.3. -/
theorem not_restrictedGaussianLaw_productKernel_twoPointSoliton_euclideanFlow :
    ¬ RestrictedGaussianLaw
      (productKernel (twoPointSoliton 20 twentyFour_le_twenty_sq) (euclideanFlow 1 (Iio 0))) :=
  not_restrictedGaussianLaw_productKernel_euclideanFlow _ timeNegFour_le_timeNegOne
    timeNegOne_sub_timeNegFour measurable_twoPointJump twoPointJump_mem
    forty_le_dist_of_twoPointJump_ne dist_twoPointSolitonZero_top_timeNegOne.le
    integral_twoPointJump_top_sub_zero.ge

/-- **Refutation of the Euclidean Proposition 3.45, full law.** The Euclidean product kernels of
the two-point soliton `𝒯 = twoPointSoliton 20` and the Gaussian shrinker on the line violate
the Gaussian regularization law of journal Definition 3.1(6). -/
theorem not_gaussianRegularizationLaw_productKernel_twoPointSoliton_euclideanFlow :
    ¬ GaussianRegularizationLaw
      (productKernel (twoPointSoliton 20 twentyFour_le_twenty_sq) (euclideanFlow 1 (Iio 0))) :=
  fun h => not_restrictedGaussianLaw_productKernel_twoPointSoliton_euclideanFlow h.restricted

/-- **Refutation of journal Proposition 3.45** for the Euclidean product. There are two metric
solitons `(𝒳¹, (μ¹_t))` and `(𝒳², (μ²_t))` over `(-∞, 0)` whose Euclidean Cartesian product
kernels violate the Gaussian regularization law of Definition 3.1(6). So their Cartesian product
(journal Definition 3.38) is not a metric flow, let alone a metric soliton. The two solitons are
the two-point soliton `𝒯 = twoPointSoliton 20` with its uniform potential, and the Gaussian
shrinker on `ℝ`. -/
theorem exists_isMetricSoliton_not_gaussianRegularizationLaw_productKernel :
    ∃ (F G : MetricFlow.{0} (Iio (0 : ℝ))) (μ : F.ConjugateHeatFlow) (ν : G.ConjugateHeatFlow),
      F.IsMetricSoliton μ ∧ G.IsMetricSoliton ν ∧
        ¬ GaussianRegularizationLaw (productKernel F G) :=
  ⟨twoPointSoliton 20 twentyFour_le_twenty_sq, euclideanFlow 1 (Iio 0),
    twoPointSolitonPotential 20 twentyFour_le_twenty_sq, gaussianShrinker 1,
    isMetricSoliton_twoPointSoliton 20 twentyFour_le_twenty_sq,
    (isMetricSoliton_gaussianShrinker 1).1,
    not_gaussianRegularizationLaw_productKernel_twoPointSoliton_euclideanFlow⟩

/-- **Refutation of journal Proposition 3.45, restricted law.** The same two metric solitons have
Euclidean product kernels violating the restricted law of journal Lemma 3.3. -/
theorem exists_isMetricSoliton_not_restrictedGaussianLaw_productKernel :
    ∃ (F G : MetricFlow.{0} (Iio (0 : ℝ))) (μ : F.ConjugateHeatFlow) (ν : G.ConjugateHeatFlow),
      F.IsMetricSoliton μ ∧ G.IsMetricSoliton ν ∧
        ¬ RestrictedGaussianLaw (productKernel F G) :=
  ⟨twoPointSoliton 20 twentyFour_le_twenty_sq, euclideanFlow 1 (Iio 0),
    twoPointSolitonPotential 20 twentyFour_le_twenty_sq, gaussianShrinker 1,
    isMetricSoliton_twoPointSoliton 20 twentyFour_le_twenty_sq,
    (isMetricSoliton_gaussianShrinker 1).1,
    not_restrictedGaussianLaw_productKernel_twoPointSoliton_euclideanFlow⟩

/-- **Refutation of journal Proposition 3.39 over intervals of times.** Let `J ⊆ (-∞, 0)` be any
set of times containing `-4` and `-1`. The restriction of the two-point soliton to `J` and the
Euclidean flow on the line over `J` are metric flows whose Euclidean product kernels violate the
Gaussian regularization law of journal Definition 3.1(6). -/
theorem not_gaussianRegularizationLaw_productKernel_restrict_euclideanFlow {J : Set ℝ}
    (hJ : J ⊆ Iio 0) (h4 : (-4 : ℝ) ∈ J) (h1 : (-1 : ℝ) ∈ J) :
    ¬ GaussianRegularizationLaw
      (productKernel ((twoPointSoliton 20 twentyFour_le_twenty_sq).restrict hJ)
        (euclideanFlow 1 J)) :=
  not_gaussianRegularizationLaw_productKernel_euclideanFlow _ (s := ⟨-4, h4⟩) (t := ⟨-1, h1⟩)
    timeNegFour_le_timeNegOne timeNegOne_sub_timeNegFour measurable_twoPointJump twoPointJump_mem
    forty_le_dist_of_twoPointJump_ne
    (x₀ := twoPointSolitonZero 20 twentyFour_le_twenty_sq timeNegOne)
    (x₁ := twoPointSolitonTop 20 twentyFour_le_twenty_sq timeNegOne)
    dist_twoPointSolitonZero_top_timeNegOne.le integral_twoPointJump_top_sub_zero.ge

/-- **Journal Proposition 3.39 fails over an interval of times, with a Euclidean factor.** Over
the interval `(-∞, 0)`, the Euclidean Cartesian product of the two-point soliton and the
Euclidean flow on the line is not a metric flow. -/
theorem exists_not_gaussianRegularizationLaw_productKernel_euclideanFlow :
    ∃ F : MetricFlow.{0} (Iio (0 : ℝ)),
      ¬ GaussianRegularizationLaw (productKernel F (euclideanFlow 1 (Iio 0))) :=
  ⟨_, not_gaussianRegularizationLaw_productKernel_twoPointSoliton_euclideanFlow⟩

/-- **Journal Proposition 3.39 fails over a compact interval of times.** There are metric flows
over `[-4, -1]` whose Euclidean Cartesian product kernels violate the Gaussian regularization
law; the second one is the Euclidean flow on the line. -/
theorem exists_not_gaussianRegularizationLaw_productKernel_Icc :
    ∃ F : MetricFlow.{0} (Icc (-4 : ℝ) (-1)),
      ¬ GaussianRegularizationLaw (productKernel F (euclideanFlow 1 (Icc (-4 : ℝ) (-1)))) :=
  ⟨_, not_gaussianRegularizationLaw_productKernel_restrict_euclideanFlow
    (fun _ hx => lt_of_le_of_lt hx.2 (by norm_num)) (by norm_num) (by norm_num)⟩

end Bamler.MetricFlow.ProductSolitonEuclidean
