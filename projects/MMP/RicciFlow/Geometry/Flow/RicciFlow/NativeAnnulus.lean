/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import RicciFlow.Geometry.Flow.RicciFlow.NativePartitionEnergy

/-! # A logarithmic barrier for chart overlap -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Compare with the affine function of logarithmic radius on
a complex annulus. Only local circle submeans are required. -/
def nativeAnnulusContract : Prop :=
  ∀ (v : ℂ → ℝ) (r R a b : ℝ), 0 < r → r < R →
    UpperSemicontinuousOn v (Metric.closedBall 0 R) →
    (∀ z : ℂ, r < ‖z‖ → ‖z‖ < R → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      CircleIntegrable v z t ∧ v z ≤ Real.circleAverage v z t) →
    (∀ z : ℂ, ‖z‖ = r ∨ ‖z‖ = R → v z ≤ a + b * Real.log ‖z‖) →
    ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ R → v z ≤ a + b * Real.log ‖z‖

open Real InnerProductSpace Metric

private theorem mean_square (z : ℂ) (t : ℝ) :
    circleAverage (fun w : ℂ => ‖w‖ ^ 2) z t = ‖z‖ ^ 2 + t ^ 2 := by
  let L := innerSL ℝ z
  have hL : HarmonicOnNhd L (closedBall z |t|) := by
    intro w _
    exact (AnalyticAt.harmonicAt (f := fun a : ℂ => a) (by fun_prop)).comp_CLM L
  have heq : EqOn (fun w : ℂ => ‖w‖ ^ 2)
      (fun w => (2 : ℝ) • L w + (t ^ 2 - ‖z‖ ^ 2)) (sphere z |t|) := by
    intro w hw
    have hs := congrArg (fun r : ℝ => r ^ 2) (mem_sphere.mp hw)
    rw [dist_comm, dist_eq_norm, norm_sub_sq_real, sq_abs] at hs
    simp only [L, innerSL_apply_apply, smul_eq_mul]
    linarith
  have hi : CircleIntegrable (fun w => (2 : ℝ) • L w) z t := by fun_prop
  rw [circleAverage_congr_sphere heq, circleAverage_fun_add hi (circleIntegrable_const _ _ _),
    circleAverage_fun_smul, hL.circleAverage_eq, circleAverage_const]
  simp only [L, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
  ring

private theorem strict_mean {v : ℂ → ℝ} {z : ℂ} {t ε : ℝ} (b : ℝ) (he : 0 < ε)
    (ht : 0 < t) (htz : t < ‖z‖) (hi : CircleIntegrable v z t)
    (hv : v z ≤ circleAverage v z t) :
    let f := fun w : ℂ => v w + b * log ‖w‖ + ε * ‖w‖ ^ 2
    CircleIntegrable f z t ∧ f z < circleAverage f z t := by
  have hl : HarmonicOnNhd (fun w : ℂ => log ‖w‖) (closedBall z |t|) := by
    intro w hw
    apply AnalyticAt.harmonicAt_log_norm (f := fun a : ℂ => a) (by fun_prop)
    intro heq
    change w = 0 at heq
    rw [heq, mem_closedBall, dist_zero_left, abs_of_pos ht] at hw
    exact htz.not_ge hw
  have hj : CircleIntegrable (fun w : ℂ => b • log ‖w‖) z t :=
    (hl.continuousOn.mono sphere_subset_closedBall).circleIntegrable'.const_smul
  have hk : CircleIntegrable (fun w : ℂ => ε • ‖w‖ ^ 2) z t := by fun_prop
  refine ⟨(hi.add hj).add hk, ?_⟩
  change v z + b * log ‖z‖ + ε * ‖z‖ ^ 2 <
    circleAverage (fun w => v w + b • log ‖w‖ + ε • ‖w‖ ^ 2) z t
  rw [circleAverage_fun_add (hi.fun_add hj) hk, circleAverage_fun_add hi hj,
    circleAverage_fun_smul, circleAverage_fun_smul, mean_square, hl.circleAverage_eq]
  simp only [smul_eq_mul]
  linarith only [hv, mul_pos he (pow_pos ht 2)]

/-- On the compact annulus a positive quadratic perturbation eliminates
interior maxima. Remove the perturbation only after comparison on both
boundary circles. -/
theorem native_annulus : nativeAnnulusContract := by
  intro v r R a b hr _ hv hm hb z hz hR
  let S := {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R}
  have hzS : z ∈ S := ⟨hz, hR⟩
  have hsub : S ⊆ closedBall 0 R := fun w hw => by
    simpa only [mem_closedBall, dist_zero_right] using hw.2
  have hsc : IsCompact S :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) hsub
  have hlog : ContinuousOn (fun w : ℂ => log ‖w‖) S :=
    continuous_norm.continuousOn.log (fun _ hw => (hr.trans_le hw.1).ne')
  have ha (ε : ℝ) (he : 0 < ε) : v z + -b * log ‖z‖ ≤ a + ε * R ^ 2 := by
    let f := fun w : ℂ => v w + -b * log ‖w‖ + ε * ‖w‖ ^ 2
    have hf : UpperSemicontinuousOn f S :=
      ((hv.mono hsub).add (continuousOn_const.mul hlog).upperSemicontinuousOn).add
        (continuousOn_const.mul (continuous_norm.continuousOn.pow 2)).upperSemicontinuousOn
    obtain ⟨w, hw, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨z, hzS⟩ hsc hf
    have hwbd : ‖w‖ = r ∨ ‖w‖ = R := by
      by_contra! h
      have hw1 := lt_of_le_of_ne hw.1 (Ne.symm h.1)
      have hw2 := lt_of_le_of_ne hw.2 h.2
      obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.mp
        (continuous_norm.continuousAt.eventually (Ioo_mem_nhds hw1 hw2))
      obtain ⟨t, ⟨hi, hmean⟩, ht0, htδ⟩ := ((hm w hw1 hw2).and
        (Ioo_mem_nhdsGT (lt_min hδ (hr.trans hw1)))).exists
      obtain ⟨hi', hlt⟩ := strict_mean (-b) he ht0 (lt_min_iff.mp htδ).2 hi hmean
      apply hlt.not_ge
      refine circleAverage_mono_on_of_le_circle hi' ?_
      intro u hu
      have hu' : u ∈ ball w δ := by
        rw [mem_ball, mem_sphere.mp hu, abs_of_pos ht0]
        exact (lt_min_iff.mp htδ).1
      exact hmax (show u ∈ S from ⟨(hδs u hu').1.le, (hδs u hu').2.le⟩)
    have hzw : f z ≤ f w := hmax hzS
    unfold f at hzw
    linarith only [hzw, hb w hwbd, mul_nonneg he.le (sq_nonneg ‖z‖),
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hw.2)).mpr
        hw.2) he.le]
  have ht : Tendsto (fun ε : ℝ => a + ε * R ^ 2) (𝓝[>] 0) (𝓝 (a + 0 * R ^ 2)) :=
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).continuousWithinAt
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have h := ge_of_tendsto ht (he.mono ha)
  linarith only [h]

end DifferentialGeometry.PDE.RicciFlow
end
