/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Cutoff.WeightedTranslate
import RicciFlow.Analysis.Cutoff.SquareRootProfile
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Smooth compact averaging of the relative quintic profile -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Cutoff

/-- The first derivative of the constant-tail profile is compactly supported. -/
theorem quinticProfile_deriv_hasCompactSupport : HasCompactSupport (deriv quinticProfile) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := 2))
  intro x hx
  have h : x < 1 ∨ 2 < x := by simpa only [mem_Icc, not_and_or, not_le] using hx
  rcases h with h | h
  · have he : quinticProfile =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact quinticProfile_eq_one hy.le
    rw [he.deriv_eq, deriv_const]
  · have he : quinticProfile =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact quinticProfile_eq_zero hy.le
    rw [he.deriv_eq, deriv_const]

/-- Smooth averaging kernel of radius one fortieth. -/
def profileBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 80
  rOut := 1 / 40
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Unit-mass nonnegative smoothing kernel. -/
def profileWeight : ℝ → ℝ := profileBump.normed volume

/-- Smooth average before the final affine normalization of the transition interval. -/
def averagedProfile (x : ℝ) : ℝ := ∫ y, profileWeight y * quinticProfile (x - y)

/-- The actual average is infinitely differentiable, although the input has only two derivatives. -/
theorem averagedProfile_contDiff : ContDiff ℝ ∞ averagedProfile := by
  exact profileBump.hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.mul ℝ ℝ) profileBump.contDiff_normed
    quinticProfile_contDiff.continuous.locallyIntegrable

private theorem weight_cont : Continuous profileWeight := profileBump.continuous_normed
private theorem weight_compact : HasCompactSupport profileWeight :=
  profileBump.hasCompactSupport_normed
private theorem weight_nonneg (x : ℝ) : 0 ≤ profileWeight x := profileBump.nonneg_normed x
private theorem weight_mass : ∫ x, profileWeight x = 1 := profileBump.integral_normed
private theorem profile_deriv_cont : Continuous (deriv quinticProfile) :=
  (quinticProfile_contDiff.deriv' (n := 1)).continuous
private theorem profile_second_cont : Continuous (deriv (deriv quinticProfile)) :=
  (quinticProfile_contDiff.deriv' (n := 1)).continuous_deriv_one

/-- First derivative of the actual smooth average is the average of the original derivative. -/
theorem averagedProfile_deriv (x : ℝ) :
    deriv averagedProfile x = ∫ y, profileWeight y * deriv quinticProfile (x - y) := by
  obtain ⟨C, hC⟩ := quinticProfile_deriv_hasCompactSupport.exists_bound_of_continuous
    profile_deriv_cont
  exact (hasDerivAt_weighted_translate weight_cont weight_compact
    quinticProfile_contDiff.continuous profile_deriv_cont
    (fun z => (quinticProfile_contDiff.differentiable (by norm_num) z).hasDerivAt) hC x).deriv

/-- Second derivatives also commute with the same smooth average. -/
theorem averagedProfile_second_deriv (x : ℝ) :
    deriv (deriv averagedProfile) x =
      ∫ y, profileWeight y * deriv (deriv quinticProfile) (x - y) := by
  have he := funext averagedProfile_deriv
  rw [he]
  obtain ⟨C, hC⟩ := quinticProfile_deriv_hasCompactSupport.deriv.exists_bound_of_continuous
    profile_second_cont
  exact (hasDerivAt_weighted_translate weight_cont weight_compact
    profile_deriv_cont profile_second_cont
    (fun z => (quinticProfile_contDiff.differentiable_deriv_two z).hasDerivAt)
    hC x).deriv

/-- Positive averaging preserves the range of the profile. -/
theorem averagedProfile_mem_Icc (x : ℝ) : averagedProfile x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg (fun y => mul_nonneg (weight_nonneg y)
    (quinticProfile_mem_Icc _).1), ?_⟩
  rw [← weight_mass]
  exact integral_mono
    (integrable_weighted_translate weight_cont weight_compact quinticProfile_contDiff.continuous x)
    (weight_cont.integrable_of_hasCompactSupport weight_compact)
    (fun y => by nlinarith only [weight_nonneg y, (quinticProfile_mem_Icc (x - y)).2])

/-- Positive averaging preserves monotonicity. -/
theorem averagedProfile_antitone : Antitone averagedProfile := by
  intro x z hxz
  apply integral_mono
    (integrable_weighted_translate weight_cont weight_compact quinticProfile_contDiff.continuous z)
    (integrable_weighted_translate weight_cont weight_compact quinticProfile_contDiff.continuous x)
  intro y
  exact mul_le_mul_of_nonneg_left (quinticProfile_antitone (sub_le_sub_right hxz y))
    (weight_nonneg y)

/-- The sharp squared-derivative constant survives positive unit-mass smoothing. -/
theorem averagedProfile_deriv_sq_le (x : ℝ) :
    deriv averagedProfile x ^ 2 ≤ (225 / 16 : ℝ) * averagedProfile x := by
  rw [averagedProfile_deriv]
  exact weighted_translate_square_le weight_cont weight_compact weight_nonneg weight_mass
    quinticProfile_contDiff.continuous profile_deriv_cont (fun y => (quinticProfile_mem_Icc y).1)
    (by norm_num) quinticProfile_deriv_sq_le x

/-- The relative lower second-derivative bound survives the same averaging. -/
theorem averagedProfile_second_deriv_ge (x : ℝ) :
    -30 * averagedProfile x ≤ deriv (deriv averagedProfile) x := by
  rw [averagedProfile_second_deriv, averagedProfile, ← integral_const_mul]
  apply integral_mono
    ((integrable_weighted_translate weight_cont weight_compact
      quinticProfile_contDiff.continuous x).const_mul (-30))
    (integrable_weighted_translate weight_cont weight_compact profile_second_cont x)
  intro y
  nlinarith only [mul_le_mul_of_nonneg_left (quinticProfile_second_deriv_ge (x - y))
    (weight_nonneg y)]

end RicciFlow.Analysis.Cutoff
