/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ProductSolitonEuclidean

/-!
# Examples: the Euclidean product of two metric solitons

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Proposition 3.45 (products of metric solitons), Definition 3.38 and Proposition 3.39 (Cartesian
products of metric flows) and Definition 3.1(6) (the Gaussian regularization law).

Sanity checks for `ProductSolitonEuclidean.lean`, at `s = -4`, `t = -1`, for the two-point
soliton `𝒯 = twoPointSoliton 20` and the Gaussian shrinker on the line:
- both factors are metric solitons;
- the concrete test function on `{0, 40} × ℝ` is 1-Lipschitz, and its evolution to time `-1` is
  not;
- the values of the test profile and its Gaussian expectations at variance `6`;
- the numerical comparison `41.8 > √(20² + 34²) = √1556`.
-/

open MeasureTheory ProbabilityTheory Set

namespace Bamler.MetricFlow.ProductSolitonEuclidean

/-! ### The two factors are metric solitons -/

example : (twoPointSoliton 20 twentyFour_le_twenty_sq).IsMetricSoliton
    (twoPointSolitonPotential 20 twentyFour_le_twenty_sq) :=
  isMetricSoliton_twoPointSoliton 20 twentyFour_le_twenty_sq

example : (euclideanFlow 1 (Iio (0 : ℝ))).IsMetricSoliton (gaussianShrinker 1) :=
  (isMetricSoliton_gaussianShrinker 1).1

/-! ### The concrete test function and its evolution -/

example : LipschitzWith 1
    (productTestFunction (twoPointSoliton 20 twentyFour_le_twenty_sq) twoPointJump) :=
  lipschitzWith_productTestFunction _ twoPointJump_mem forty_le_dist_of_twoPointJump_ne

example : ¬ LipschitzWith 1 fun x =>
    ∫ y, productTestFunction (twoPointSoliton 20 twentyFour_le_twenty_sq) twoPointJump y
      ∂productKernel (twoPointSoliton 20 twentyFour_le_twenty_sq) (euclideanFlow 1 (Iio 0))
        timeNegFour timeNegOne timeNegFour_le_timeNegOne x :=
  not_lipschitzWith_integral_productKernel_euclideanFlow _ _ timeNegOne_sub_timeNegFour
    measurable_twoPointJump twoPointJump_mem dist_twoPointSolitonZero_top_timeNegOne.le
    integral_twoPointJump_top_sub_zero.ge

/-- The jump on `{0, 40}` evolves to values `5` and `15` at the points `0` and `20`. -/
example : ∫ y, twoPointJump y ∂(twoPointSoliton 20 twentyFour_le_twenty_sq).kernel timeNegFour
    timeNegOne timeNegFour_le_timeNegOne
      (twoPointSolitonZero 20 twentyFour_le_twenty_sq timeNegOne) = 5 := by
  have hp : twoPointSolitonStay (timeNegFour : ℝ) timeNegOne = 3 / 4 :=
    twoPointSolitonStay_neg_four_neg_one
  rw [integral_twoPointSoliton_zero, twoPointJump_zero, twoPointJump_top, hp]
  norm_num

/-! ### The test profile and its Gaussian expectations -/

example : testProfile 0 = 0 := by
  norm_num [testProfile, clipRamp]

example : testProfile 34 = 162 / 5 := by
  norm_num [testProfile, clipRamp]

example : ∫ w, testProfile w ∂gaussianReal 0 6 ≤ 3 / 10 := by
  have h := integral_testProfile_gaussianReal_zero_le 6
  norm_num at h ⊢
  linarith

example : 321 / 10 ≤ ∫ w, testProfile w ∂gaussianReal 34 6 := by
  have h := le_integral_testProfile_gaussianReal_thirtyFour 6
  norm_num at h ⊢
  linarith

/-! ### The numerical comparison -/

example : Real.sqrt (20 ^ 2 + 34 ^ 2) < 209 / 5 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-! ### The headlines -/

example : ¬ GaussianRegularizationLaw
    (productKernel (twoPointSoliton 20 twentyFour_le_twenty_sq) (euclideanFlow 1 (Iio 0))) :=
  not_gaussianRegularizationLaw_productKernel_twoPointSoliton_euclideanFlow

example : ∃ F G : MetricFlow.{0} (Icc (-4 : ℝ) (-1)),
    ¬ GaussianRegularizationLaw (productKernel F G) :=
  ⟨_, _, (exists_not_gaussianRegularizationLaw_productKernel_Icc).choose_spec⟩

end Bamler.MetricFlow.ProductSolitonEuclidean
