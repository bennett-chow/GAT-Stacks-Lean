/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.Profile
import RicciFlow.Analysis.Calculus.SmoothTransitionIntegral

/-! # Gaussian profile bounds for smooth thresholds

The profile is nonnegative and bounded by its midpoint value. A transition of
width epsilon has integrated profile at most epsilon times that midpoint value.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

theorem standardGaussianProfile_nonneg (a : ℝ) : 0 ≤ standardGaussianProfile a := by
  by_cases ha : a ∈ Ioo (0 : ℝ) 1
  · exact (standardGaussianProfile_pos ha).le
  · simp [standardGaussianProfile, ha]

theorem standardGaussianProfile_le_half (a : ℝ) :
    standardGaussianProfile a ≤ standardGaussianProfile (1/2) := by
  rw [standardGaussianProfile_half]
  by_cases ha : a ∈ Ioo (0 : ℝ) 1
  · rw [standardGaussianProfile, ite_eq_left ha]
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero]
    apply mul_le_of_le_one_right (by positivity)
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  · simp only [standardGaussianProfile, ite_eq_right ha]
    positivity

/-- A full unit transition has integrated Gaussian profile at most its midpoint value. -/
theorem intervalIntegral_profile_smoothTransition {a b : ℝ} (ha : a ≤ 0) (hb : 1 ≤ b) :
    (∫ r in a..b, standardGaussianProfile (Real.smoothTransition r)) ≤
      standardGaussianProfile (1/2) := by
  let F : ℝ → ℝ := fun r => standardGaussianProfile (Real.smoothTransition r)
  have hc : Continuous F := continuousOn_standardGaussianProfile.comp_continuous
    Real.smoothTransition.continuous
      (fun r => ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩)
  have h0 : (∫ r in a..0, F r) = 0 := by
    calc
      _ = ∫ _ in a..(0 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le ha] at hr
        simp only [F, Real.smoothTransition.zero_of_nonpos hr.2, standardGaussianProfile_zero]
      _ = 0 := by simp
  have h1 : (∫ r in (1 : ℝ)..b, F r) = 0 := by
    calc
      _ = ∫ _ in (1 : ℝ)..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hb] at hr
        simp only [F, Real.smoothTransition.one_of_one_le hr.1, standardGaussianProfile_one]
      _ = 0 := by simp
  have h01 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) a 0) (hc.intervalIntegrable 0 1)
  have h1b := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) a 1) (hc.intervalIntegrable 1 b)
  have hm := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (hc.intervalIntegrable (μ := volume) 0 1)
    (intervalIntegrable_const (c := standardGaussianProfile (1/2)))
    (fun r _ => standardGaussianProfile_le_half (Real.smoothTransition r))
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hm
  change (∫ r in a..b, F r) ≤ _
  linarith

/-- The profile error of a threshold is at most its width times the midpoint value. -/
theorem intervalIntegral_profile_scaled_smoothTransition {ε L U z : ℝ} (hε : 0 < ε)
    (hL : L + ε ≤ z) (hU : z ≤ U) :
    (∫ r in L..U, standardGaussianProfile (Real.smoothTransition ((z-r)/ε))) ≤
      ε * standardGaussianProfile (1/2) := by
  have h0 : (z-U)/ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hU) hε.le
  have h1 : 1 ≤ (z-L)/ε := (le_div_iff₀ hε).mpr (by linarith)
  calc
    _ = ε * ∫ r in (z-U)/ε..(z-L)/ε, standardGaussianProfile (Real.smoothTransition r) := by
      simp only [sub_div]
      exact intervalIntegral.integral_comp_sub_div
        (fun r => standardGaussianProfile (Real.smoothTransition r)) hε.ne' (z/ε)
    _ ≤ _ := mul_le_mul_of_nonneg_left (intervalIntegral_profile_smoothTransition h0 h1) hε.le

end ProbabilityTheory
