/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineNormalizedEntropyCutoff
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryTruncatedProfile

/-! # The physical four-dimensional normalization of the truncated Nash density

Bamler III v2, `eq_general_fs_bounds` and `eq_fsetaefs`, use the dimensionless
density exp(-f). The physical kernel is K = (4πτ)^(-n/2) exp(-f).
For n=4 and τ=ρ² the factor below is exactly (4πρ²)². The same normalization
is recorded in *The Ricci Flow: Techniques and Applications*, Part III,
MSM163, `tex/chapters/chapter17.tex`, equation `notes_and_commentary:lbl8`.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Multiplication by the physical normalization gives exactly the existing
dimensionless truncated entropy, with the same truncation scale. -/
theorem closedLine_truncated_nash_density_mul_normalization (δ c z : ℝ) :
    c * closedLineTruncatedNashDensity δ c z =
      Closing.splittingTrajectoryTruncatedEntropy δ (c*z) := by
  unfold closedLineTruncatedNashDensity positiveSourceTimeTransition
    Closing.splittingTrajectoryTruncatedEntropy Closing.splittingTrajectoryEntropyCutoff
  ring

/-- The physical density is the normalized dimensionless density. The zero
case is also literal, since both logarithmic products vanish there. -/
theorem closedLine_truncated_nash_density_eq_inv_mul (δ c z : ℝ) :
    closedLineTruncatedNashDensity δ c z =
      c⁻¹ * Closing.splittingTrajectoryTruncatedEntropy δ (c*z) := by
  by_cases hc : c = 0
  · simp [hc,closedLineTruncatedNashDensity]
  · apply mul_left_cancel₀ hc
    rw [closedLine_truncated_nash_density_mul_normalization,
      ← mul_assoc,mul_inv_cancel₀ hc,one_mul]

/-- The normalization is a fourth power of the kernel age radius. -/
def closedLineFourDimensionalNashNormalization (ρ : ℝ) : ℝ :=
  (4 * Real.pi * ρ^2)^2

theorem closedLineFourDimensionalNashNormalization_pos {ρ : ℝ} (hρ : 0 < ρ) :
    0 < closedLineFourDimensionalNashNormalization ρ := by
  unfold closedLineFourDimensionalNashNormalization
  positivity

theorem closedLineFourDimensionalNashNormalization_mono {ρ σ : ℝ}
    (hρ : 0 ≤ ρ) (hρσ : ρ ≤ σ) :
    closedLineFourDimensionalNashNormalization ρ ≤
      closedLineFourDimensionalNashNormalization σ := by
  have hσ : 0 ≤ σ := hρ.trans hρσ
  have hs : ρ^2 ≤ σ^2 := (sq_le_sq₀ hρ hσ).2 hρσ
  apply (sq_le_sq₀ (by positivity) (by positivity)).2
  exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- One height works for every truncation parameter on a bounded interval of
dimensionless densities. No singular cutoff or trajectory is used to choose it. -/
theorem closedLine_truncated_entropy_uniform_height (U : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ δ z, z ∈ Icc 0 U →
      |Closing.splittingTrajectoryTruncatedEntropy δ z| ≤ B := by
  obtain ⟨B,hB,hbound⟩ := closedLine_uniform_truncated_nash_density_bound
    (a := 1) (b := 1) (M := U) (by norm_num)
  refine ⟨B,hB,?_⟩
  intro δ z hz
  have he := congrArg abs (closedLine_truncated_nash_density_mul_normalization δ 1 z)
  simp only [one_mul] at he
  rw [← he]
  exact hbound δ 1 z ⟨le_rfl,le_rfl⟩ hz

/-- A literal physical kernel cap on a strict compact age band yields one
bound for all truncations and all ages on that band. -/
theorem closedLine_truncated_nash_density_uniform_age_band {α β M : ℝ}
    (hα : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ δ ρ z, ρ ∈ Icc α β → z ∈ Icc 0 M →
      |closedLineTruncatedNashDensity δ
        (closedLineFourDimensionalNashNormalization ρ) z| ≤ B := by
  let a := closedLineFourDimensionalNashNormalization α
  let b := closedLineFourDimensionalNashNormalization β
  obtain ⟨H,hH,hheight⟩ := closedLine_truncated_entropy_uniform_height (b*M)
  have ha : 0 < a := closedLineFourDimensionalNashNormalization_pos hα
  refine ⟨H/a,div_nonneg hH ha.le,?_⟩
  intro δ ρ z hρ hz
  have hρ₀ : 0 < ρ := hα.trans_le hρ.1
  have hlo : a ≤ closedLineFourDimensionalNashNormalization ρ :=
    closedLineFourDimensionalNashNormalization_mono hα.le hρ.1
  have hhi : closedLineFourDimensionalNashNormalization ρ ≤ b :=
    closedLineFourDimensionalNashNormalization_mono hρ₀.le hρ.2
  have hcz : closedLineFourDimensionalNashNormalization ρ * z ∈ Icc 0 (b*M) := by
    refine ⟨mul_nonneg
      (closedLineFourDimensionalNashNormalization_pos hρ₀).le hz.1,?_⟩
    exact mul_le_mul hhi hz.2 hz.1 (by
      dsimp [b,closedLineFourDimensionalNashNormalization]
      positivity)
  have hb := hheight δ _ hcz
  rw [← closedLine_truncated_nash_density_mul_normalization δ
    (closedLineFourDimensionalNashNormalization ρ) z,abs_mul,
    abs_of_pos (closedLineFourDimensionalNashNormalization_pos hρ₀)] at hb
  apply (le_div_iff₀ ha).2
  exact (by simpa only [mul_comm] using
    (mul_le_mul_of_nonneg_right hlo (abs_nonneg
      (closedLineTruncatedNashDensity δ
        (closedLineFourDimensionalNashNormalization ρ) z))).trans hb)

/-- Measurability is retained before the shell integral is formed. -/
theorem closedLine_truncated_nash_density_aestronglyMeasurable
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {c k : X → ℝ}
    {δ : ℝ} (hδ : 0 < δ) (hc : AEStronglyMeasurable c μ)
    (hk : AEStronglyMeasurable k μ) :
    AEStronglyMeasurable (fun x => closedLineTruncatedNashDensity δ (c x) (k x)) μ := by
  simp_rw [closedLine_truncated_nash_density_eq_inv_mul]
  exact hc.inv₀.mul ((Closing.splittingTrajectoryTruncatedEntropy_contDiff hδ).continuous
    |>.comp_aestronglyMeasurable (hc.mul hk))

end RicciFlow.VolumeDichotomy
