/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Smooth scalar truncation by integrating a centered bump

The primitive is the identity on the inner interval, is bounded by the
outer radius and has derivative in [0,1]. Its plateau need not equal the
outer radius. The same construction serves narrow and wide transition bands.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace ContDiffBump

/-- The centered primitive of a real bump. -/
def integralFromZero (b : ContDiffBump (0 : ℝ)) (x : ℝ) : ℝ :=
  ∫ t in 0..x, b t

/-- The derivative is the original smooth bump, including at both
transition thresholds and at the origin. -/
theorem hasDerivAt_integralFromZero (b : ContDiffBump (0 : ℝ)) (x : ℝ) :
    HasDerivAt b.integralFromZero (b x) x :=
  intervalIntegral.integral_hasDerivAt_right (b.continuous.intervalIntegrable 0 x)
    b.continuous.stronglyMeasurable.stronglyMeasurableAtFilter b.continuous.continuousAt

@[simp]
theorem deriv_integralFromZero (b : ContDiffBump (0 : ℝ)) :
    deriv b.integralFromZero = b := by
  funext x
  exact (b.hasDerivAt_integralFromZero x).deriv

/-- The primitive is globally smooth. -/
theorem contDiff_integralFromZero (b : ContDiffBump (0 : ℝ)) :
    ContDiff ℝ ∞ b.integralFromZero :=
  contDiff_infty_iff_deriv.mpr ⟨fun x => (b.hasDerivAt_integralFromZero x).differentiableAt,
    by rw [b.deriv_integralFromZero]; exact b.contDiff⟩

/-- Inside the inner closed interval, the primitive is exactly the identity. -/
theorem integralFromZero_eq_self (b : ContDiffBump (0 : ℝ)) {x : ℝ}
    (hx : |x| ≤ b.rIn) : b.integralFromZero x = x := by
  have he : b.integralFromZero x = ∫ _t in (0 : ℝ)..x, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    apply b.one_of_mem_closedBall
    change dist t (0 : ℝ) ≤ b.rIn
    rw [Real.dist_eq, sub_zero]
    have habs : |t| ≤ |x| := by
      rcases le_total 0 x with h | h
      · have ht' : t ∈ Icc 0 x := by simpa only [uIcc_of_le h] using ht
        rw [abs_of_nonneg ht'.1, abs_of_nonneg h]
        exact ht'.2
      · have ht' : t ∈ Icc x 0 := by simpa only [uIcc_of_ge h] using ht
        rw [abs_of_nonpos ht'.2, abs_of_nonpos h]
        exact neg_le_neg ht'.1
    exact habs.trans hx
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using he

/-- Centering an even bump at zero gives an odd primitive. -/
theorem integralFromZero_neg (b : ContDiffBump (0 : ℝ)) (x : ℝ) :
    b.integralFromZero (-x) = -b.integralFromZero x := by
  have h := intervalIntegral.integral_comp_neg (fun t => b t) (a := 0) (b := x)
  simp only [b.neg, neg_zero] at h
  rw [intervalIntegral.integral_symm 0 (-x)] at h
  change b.integralFromZero x = -b.integralFromZero (-x) at h
  linarith only [h]

/-- The primitive stays within the outer radius even for arguments outside
the support of the bump. -/
theorem abs_integralFromZero_le (b : ContDiffBump (0 : ℝ)) (x : ℝ) :
    |b.integralFromZero x| ≤ b.rOut := by
  have hbasic (y : ℝ) : |b.integralFromZero y| ≤ |y| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := y) (C := 1) (f := fun t => b t)
      (fun t _ => by simpa only [Real.norm_eq_abs, abs_of_nonneg b.nonneg] using b.le_one)
    simpa only [integralFromZero, Real.norm_eq_abs, sub_zero, one_mul] using h
  have hpos (y : ℝ) (hy : 0 ≤ y) : |b.integralFromZero y| ≤ b.rOut := by
    by_cases hle : y ≤ b.rOut
    · exact (hbasic y).trans (by simpa only [abs_of_nonneg hy] using hle)
    have hRy : b.rOut ≤ y := (not_le.mp hle).le
    have hzero : (∫ t in b.rOut..y, b t) = 0 := by
      calc
        _ = ∫ _t in b.rOut..y, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          have ht' : t ∈ Icc b.rOut y := by simpa only [uIcc_of_le hRy] using ht
          apply b.zero_of_le_dist
          simpa only [Real.dist_eq, sub_zero,
            abs_of_nonneg (b.rOut_pos.le.trans ht'.1)] using ht'.1
        _ = 0 := intervalIntegral.integral_zero
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (b.continuous.intervalIntegrable (μ := volume) 0 b.rOut)
      (b.continuous.intervalIntegrable b.rOut y)
    rw [hzero, add_zero] at hadd
    change b.integralFromZero b.rOut = b.integralFromZero y at hadd
    rw [← hadd]
    simpa only [abs_of_pos b.rOut_pos] using hbasic b.rOut
  rcases le_total 0 x with hx | hx
  · exact hpos x hx
  · have h := hpos (-x) (neg_nonneg.mpr hx)
    simpa only [b.integralFromZero_neg, abs_neg] using h

end ContDiffBump
