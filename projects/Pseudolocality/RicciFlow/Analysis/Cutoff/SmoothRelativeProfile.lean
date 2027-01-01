/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Cutoff.ProfileMollification
import RicciFlow.Analysis.Cutoff.SquareRootLipschitz

/-! # An actual smooth profile with the original relative cutoff constants -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Cutoff

/-- Affine normalization of the smooth average restores the original plateau intervals. -/
def smoothRelativeProfile (s : ℝ) : ℝ := averagedProfile ((21 / 20 : ℝ) * s - 3 / 40)

/-- The normalized profile is infinitely differentiable. -/
theorem smoothRelativeProfile_contDiff : ContDiff ℝ ∞ smoothRelativeProfile :=
  averagedProfile_contDiff.comp (by fun_prop)

/-- The normalized profile takes values in the original unit interval. -/
theorem smoothRelativeProfile_mem_Icc (s : ℝ) :
    smoothRelativeProfile s ∈ Icc (0 : ℝ) 1 := averagedProfile_mem_Icc _

/-- The normalized profile is nonincreasing. -/
theorem smoothRelativeProfile_antitone : Antitone smoothRelativeProfile := by
  intro x y hxy
  apply averagedProfile_antitone
  linarith

private theorem weight_small {y : ℝ} (hy : profileWeight y ≠ 0) : |y| < (1 / 40 : ℝ) := by
  have hm : y ∈ Function.support (profileBump.normed volume) := hy
  rw [profileBump.support_normed_eq] at hm
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, profileBump] using hm

/-- The plateau equal to one includes the original left junction. -/
theorem smoothRelativeProfile_eq_one {s : ℝ} (hs : s ≤ 1) :
    smoothRelativeProfile s = 1 := by
  change (∫ y, profileWeight y * quinticProfile ((21 / 20 : ℝ) * s - 3 / 40 - y)) = 1
  rw [← profileBump.integral_normed (μ := volume)]
  apply integral_congr_ae
  filter_upwards with y
  change profileWeight y * quinticProfile _ = profileWeight y
  by_cases hy : profileWeight y = 0
  · simp only [hy, zero_mul]
  · have hb := abs_lt.mp (weight_small hy)
    rw [quinticProfile_eq_one (by linarith), mul_one]

/-- The zero plateau includes the original right junction. -/
theorem smoothRelativeProfile_eq_zero {s : ℝ} (hs : 2 ≤ s) :
    smoothRelativeProfile s = 0 := by
  change (∫ y, profileWeight y * quinticProfile ((21 / 20 : ℝ) * s - 3 / 40 - y)) = 0
  apply integral_eq_zero_of_ae
  filter_upwards with y
  change profileWeight y * quinticProfile _ = 0
  by_cases hy : profileWeight y = 0
  · simp only [hy, zero_mul]
  · have hb := abs_lt.mp (weight_small hy)
    rw [quinticProfile_eq_zero (by linarith), mul_zero]

private theorem smooth_deriv (s : ℝ) :
    deriv smoothRelativeProfile s =
      deriv averagedProfile ((21 / 20 : ℝ) * s - 3 / 40) * (21 / 20) := by
  unfold smoothRelativeProfile
  simpa only [Function.comp_def, id_eq, mul_one] using
    ((averagedProfile_contDiff.differentiable (by simp) _).hasDerivAt.comp s
    (((hasDerivAt_id s).const_mul (21 / 20 : ℝ)).sub_const (3 / 40))).deriv

private theorem smooth_second_deriv (s : ℝ) :
    deriv (deriv smoothRelativeProfile) s =
      deriv (deriv averagedProfile) ((21 / 20 : ℝ) * s - 3 / 40) * (21 / 20) ^ 2 := by
  rw [funext smooth_deriv]
  have hd := (((contDiff_infty_iff_deriv.mp averagedProfile_contDiff).2.differentiable
    (by simp) _).hasDerivAt.comp s
    (((hasDerivAt_id s).const_mul (21 / 20 : ℝ)).sub_const (3 / 40))).mul_const (21 / 20)
  have hh := hd.deriv
  simp only [Function.comp_def, id_eq, mul_one] at hh
  rw [hh]
  ring

/-- The smooth profile has a stronger relative squared-derivative bound of sixteen. -/
theorem smoothRelativeProfile_deriv_sq_le_sixteen (s : ℝ) :
    deriv smoothRelativeProfile s ^ 2 ≤ 16 * smoothRelativeProfile s := by
  rw [smooth_deriv, smoothRelativeProfile]
  have hb := averagedProfile_deriv_sq_le ((21 / 20 : ℝ) * s - 3 / 40)
  have h0 := (averagedProfile_mem_Icc ((21 / 20 : ℝ) * s - 3 / 40)).1
  nlinarith

/-- The first original relative cutoff bound holds everywhere, including the zero set. -/
theorem smoothRelativeProfile_deriv_sq_le (s : ℝ) :
    deriv smoothRelativeProfile s ^ 2 ≤ 40 * smoothRelativeProfile s := by
  have h0 := (smoothRelativeProfile_mem_Icc s).1
  nlinarith only [smoothRelativeProfile_deriv_sq_le_sixteen s, h0]

/-- The original second-derivative lower bound survives smoothing and rescaling. -/
theorem smoothRelativeProfile_second_deriv_ge (s : ℝ) :
    -40 * smoothRelativeProfile s ≤ deriv (deriv smoothRelativeProfile) s := by
  rw [smooth_second_deriv, smoothRelativeProfile]
  have hb := averagedProfile_second_deriv_ge ((21 / 20 : ℝ) * s - 3 / 40)
  have h0 := (averagedProfile_mem_Icc ((21 / 20 : ℝ) * s - 3 / 40)).1
  nlinarith

/-- The square root is globally two-Lipschitz across both plateaus. -/
theorem smoothRelativeProfile_sqrt_lipschitz :
    LipschitzWith 2 (fun s => Real.sqrt (smoothRelativeProfile s)) :=
  sqrt_two_lipschitz_of_relative_deriv
    (smoothRelativeProfile_contDiff.differentiable (by simp))
    (fun s => (smoothRelativeProfile_mem_Icc s).1) smoothRelativeProfile_deriv_sq_le_sixteen

/-- One actual smooth function satisfies all original relative profile requirements. -/
theorem exists_smooth_relative_cutoff_profile :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ Antitone φ ∧
      (∀ s, φ s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s ≤ 1, φ s = 1) ∧ (∀ s, 2 ≤ s → φ s = 0) ∧
      (∀ s, deriv φ s ^ 2 ≤ 40 * φ s) ∧
      (∀ s, -40 * φ s ≤ deriv (deriv φ) s) ∧
      LipschitzWith 2 (fun s => Real.sqrt (φ s)) := by
  exact ⟨smoothRelativeProfile, smoothRelativeProfile_contDiff, smoothRelativeProfile_antitone,
    smoothRelativeProfile_mem_Icc, fun _ => smoothRelativeProfile_eq_one,
    fun _ => smoothRelativeProfile_eq_zero, smoothRelativeProfile_deriv_sq_le,
    smoothRelativeProfile_second_deriv_ge, smoothRelativeProfile_sqrt_lipschitz⟩

end RicciFlow.Analysis.Cutoff
