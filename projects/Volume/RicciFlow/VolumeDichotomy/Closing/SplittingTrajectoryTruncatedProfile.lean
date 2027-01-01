/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-! # The literal truncated Nash density

For z = exp(-f), this is f·η_δ(exp(-f)) from Bamler III v2 `eq_fsetaefs`.
The height bound is chosen before any spatial cutoff. Gaussian kernel upper
bounds supply U; neither the height bound nor the dominating entropy density
contains the singular cutoff scale.
-/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.VolumeDichotomy.Closing

/-- The smooth density cutoff, zero left of δ and equal to z right of 2δ. -/
def splittingTrajectoryEntropyCutoff (δ z : ℝ) : ℝ :=
  z * Real.smoothTransition ((z-δ)/δ)

/-- The actual truncated entropy density, with a smooth extension at zero. -/
def splittingTrajectoryTruncatedEntropy (δ z : ℝ) : ℝ :=
  -Real.log z * splittingTrajectoryEntropyCutoff δ z

/-- The density cutoff is globally smooth. -/
theorem splittingTrajectoryEntropyCutoff_contDiff (δ : ℝ) :
    ContDiff ℝ ∞ (splittingTrajectoryEntropyCutoff δ) := by
  exact contDiff_id.mul ((Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_id.sub contDiff_const).div_const δ))

/-- The entire left half-line is flat for a positive truncation scale. -/
theorem splittingTrajectoryEntropyCutoff_zero {δ z : ℝ} (hδ : 0 < δ) (hz : z ≤ δ) :
    splittingTrajectoryEntropyCutoff δ z = 0 := by
  unfold splittingTrajectoryEntropyCutoff
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) hδ.le),mul_zero]

/-- The cutoff has the manuscript's exact linear tail. -/
theorem splittingTrajectoryEntropyCutoff_tail {δ z : ℝ} (hδ : 0 < δ) (hz : 2 * δ ≤ z) :
    splittingTrajectoryEntropyCutoff δ z = z := by
  unfold splittingTrajectoryEntropyCutoff
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith)),mul_one]

/-- On nonnegative densities the cutoff lies between zero and the density. -/
theorem splittingTrajectoryEntropyCutoff_mem_Icc (δ : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    splittingTrajectoryEntropyCutoff δ z ∈ Icc 0 z := by
  constructor
  · exact mul_nonneg hz (Real.smoothTransition.nonneg _)
  · exact (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) hz).trans_eq
      (mul_one z)

/-- Flatness of the cutoff removes the logarithmic singularity at zero. -/
theorem splittingTrajectoryTruncatedEntropy_contDiff {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (splittingTrajectoryTruncatedEntropy δ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    have he : splittingTrajectoryTruncatedEntropy δ =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hδ] with z hz
      simp only [splittingTrajectoryTruncatedEntropy,
        splittingTrajectoryEntropyCutoff_zero hδ hz.le,mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (Real.contDiffAt_log.mpr hz).neg.mul
      (splittingTrajectoryEntropyCutoff_contDiff δ).contDiffAt

/-- One positive height bound works for every value of every kernel capped by U.
In particular this constant is independent of the later singular cutoff. -/
theorem splittingTrajectoryTruncatedEntropy_uniform_height {δ : ℝ} (hδ : 0 < δ)
    (U : ℝ) : ∃ B > 0, ∀ z ∈ Icc 0 U,
      |splittingTrajectoryTruncatedEntropy δ z| ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) U)).bddAbove_image
    (splittingTrajectoryTruncatedEntropy_contDiff hδ).continuous.abs.continuousOn
  refine ⟨|B|+1,by positivity,fun z hz => ?_⟩
  exact (hB (mem_image_of_mem _ hz)).trans (by linarith [le_abs_self B])

/-- The untruncated absolute entropy density dominates every truncation. -/
theorem splittingTrajectoryTruncatedEntropy_abs_le (δ : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    |splittingTrajectoryTruncatedEntropy δ z| ≤ |Real.log z| * z := by
  have hc := splittingTrajectoryEntropyCutoff_mem_Icc δ hz
  change |-Real.log z * splittingTrajectoryEntropyCutoff δ z| ≤ _
  rw [abs_mul,abs_neg,abs_of_nonneg hc.1]
  exact mul_le_mul_of_nonneg_left hc.2 (abs_nonneg _)

/-- Nonzero truncated density forces the positive kernel superlevel condition. -/
theorem splittingTrajectoryTruncatedEntropy_support {δ z : ℝ} (hδ : 0 < δ)
    (hz : splittingTrajectoryTruncatedEntropy δ z ≠ 0) : δ < z := by
  by_contra hn
  apply hz
  simp only [splittingTrajectoryTruncatedEntropy,
    splittingTrajectoryEntropyCutoff_zero hδ (le_of_not_gt hn),mul_zero]

/-- At every nonnegative kernel value the truncation is eventually exact. -/
theorem splittingTrajectoryTruncatedEntropy_tendsto (z : ℝ) (hz : 0 ≤ z) :
    Tendsto (fun δ => splittingTrajectoryTruncatedEntropy δ z) (𝓝[>] 0)
      (𝓝 (-Real.log z * z)) := by
  by_cases hz0 : z = 0
  · subst z
    simpa only [splittingTrajectoryTruncatedEntropy,splittingTrajectoryEntropyCutoff,
      zero_mul,mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0))
  · have hzpos : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
    have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < z/2 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hzpos))
    have he : (fun δ : ℝ => splittingTrajectoryTruncatedEntropy δ z) =ᶠ[𝓝[>] 0]
        (fun _ => -Real.log z * z) := by
      filter_upwards [self_mem_nhdsWithin,hsmall] with δ hδ hδsmall
      exact congrArg (fun a => -Real.log z * a)
        (splittingTrajectoryEntropyCutoff_tail hδ (by linarith))
    exact Filter.Tendsto.congr' (Filter.EventuallyEq.symm he) tendsto_const_nhds

end RicciFlow.VolumeDichotomy.Closing
