/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMetric
import OriginalDiscSubmeanSources

/-! # The dilation and recovery rules on affine discs -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The derivative is the weighted mean of the original real
quadratic form at the displaced points. -/
def nativeDiscTestContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : E → ℝ) (x v : E) (R : ℝ), 1 < R →
    (∀ z ∈ ball (0 : ℂ) R, ContDiffAt ℝ 2 u (x + z • v)) →
    let G := fun z : ℂ => nativeDiscLevi u (x + z • v) v
    let V := fun w : E => nativeDiscMean (fun z : ℂ => u (x + z • w)) - u x
    HasDerivAt (fun s : ℝ => V (s • v))
      (nativeDiscMean (fun z => (1 - ‖z‖ ^ 2) * G z)) 1 ∧
    (∀ a : ℝ, (∀ z ∈ closedBall (0 : ℂ) 1, a ≤ G z) → a / 4 ≤ V v) ∧
    ((∀ z ∈ closedBall (0 : ℂ) 1, G z = 0) → V v = 0)

/-- A small-disc estimate at the chosen point already controls
every tangent there. No constants across centers are needed. -/
def nativeDiscRecoveryContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : E → ℝ) (x : E) (B : ℝ), ContDiffAt ℝ 2 u x →
    (∀ᶠ w in 𝓝 (0 : E), nativeDiscMean (fun z : ℂ => u (x + z • w)) - u x ≤ B * ‖w‖ ^ 2) →
    ∀ v : E, nativeDiscLevi u x v ≤ 4 * B * ‖v‖ ^ 2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem mean_congr_closed {f g : ℂ → ℝ}
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, f z = g z) :
    nativeDiscMean f = nativeDiscMean g := by
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le zero_le_one] at hr
  exact congrArg (fun x : ℝ => 2 * r * x) (Real.circleAverage_congr_sphere (fun z hz =>
    h z (closedBall_subset_closedBall (by rw [abs_of_nonneg hr.1]; exact hr.2)
      (sphere_subset_closedBall hz))))

/-- The two slots of the real metric give twice the complex
form. This cancels the half in the dilation identity. -/
theorem native_disc_test : nativeDiscTestContract := by
  intro E _ _ u x v R hr hu G V
  let W := fun z : ℂ => u (x + z • v)
  let H := fderiv ℝ (fderiv ℝ W)
  let d := fun z => H z 1 1 + H z Complex.I Complex.I
  have hp : W 0 = u x := by simp [W]
  have hc : ContDiffOn ℝ 2 W (ball 0 R) := fun z hz =>
    (native_disc_metric u x v z (hu z hz)).1.contDiffWithinAt
  have hd (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : d z = 2 * G z :=
    (native_disc_metric u x v z (hu z (closedBall_subset_ball hr hz))).2
  obtain ⟨hl, he⟩ := native_disc_comparison W R hr hc
  refine ⟨?_, ?_, ?_⟩
  · have ht := native_disc_dilation W R hr hc
    have hV : (fun s : ℝ => V (s • v)) =
        (fun s : ℝ => nativeDiscMean (fun z => W (s • z)) - W 0) := by
      funext s
      rw [hp]
      unfold W V
      simp only [smul_assoc, smul_comm s]
    rw [hV]
    refine ht.congr_deriv ?_
    have h := mean_congr_closed (f := fun z => (1 - ‖z‖ ^ 2) * d z)
      (g := fun z => 2 * ((1 - ‖z‖ ^ 2) * G z)) (by
        intro z hz
        rw [hd z hz]
        ring)
    rw [native_disc_rules.2.1] at h
    exact (congrArg (fun a : ℝ => a / 2) h).trans (by ring)
  · intro a ha
    have h := hl (a / 2) (fun z hz => by
      change 4 * (a / 2) ≤ d z
      rw [hd z hz]
      linarith only [ha z hz])
    rw [hp] at h
    change a / 4 ≤ nativeDiscMean W - u x
    linarith only [h]
  · intro h
    have hm := he (fun z hz => (hd z hz).trans (by rw [h z hz, mul_zero]))
    exact sub_eq_zero.mpr (hm.trans hp)

private theorem levi_at (u : E → ℝ) (x v : E) (h : ContDiffAt ℝ 2 u x) :
    ContinuousAt (fun y => nativeDiscLevi u y v) x := by
  have hd := ((h.fderiv_right (m := 1) (by decide)).fderiv_right (m := 0)
    (by decide)).continuousAt
  exact (((hd.clm_apply continuousAt_const).clm_apply continuousAt_const).add
    ((hd.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const _

private theorem levi_real_scale (u : E → ℝ) (x v : E) (s : ℝ) :
    nativeDiscLevi u x (s • v) = s ^ 2 * nativeDiscLevi u x v := by
  unfold nativeDiscLevi
  simp only [smul_comm Complex.I s, map_smul, smul_apply, smul_eq_mul]
  ring

/-- Recover at one point at a time. Test a hypothetical
strict excess on a sufficiently short disc in that direction. -/
theorem native_disc_recovery : nativeDiscRecoveryContract := by
  intro E _ _ u x B hu h v
  by_contra! hn
  obtain ⟨a, ha, ha'⟩ := exists_between hn
  have hi : ∀ᶠ y in 𝓝 x, a < nativeDiscLevi u y v :=
    (levi_at u x v hu).eventually (lt_mem_nhds ha')
  obtain ⟨δ, hδ, hm⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hu.eventually (by decide)).and hi)
  have hv : Tendsto (fun s : ℝ => s • v) (𝓝[>] 0) (𝓝 (0 : E)) := by
    simpa using! ((continuous_id.smul continuous_const :
      Continuous (fun s : ℝ => s • v)).continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hspos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hs', hb⟩ := (hspos.and
    ((hv.eventually (ball_mem_nhds _ (half_pos hδ))).and (hv.eventually h))).exists
  have hs0 : 0 < s := hs
  have ht (z : ℂ) (hz : z ∈ ball (0 : ℂ) 2) :
      x + z • s • v ∈ ball x δ := by
    rw [mem_ball, dist_zero_right] at hz
    rw [dist_zero_right] at hs'
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    linarith only [mul_le_mul_of_nonneg_right hz.le (norm_nonneg (s • v)), hs']
  have hd := (native_disc_test u x (s • v) 2 (by norm_num)
    (fun z hz => (hm _ (ht z hz)).1)).2.1 (s ^ 2 * a) (by
      intro z hz
      simp only [levi_real_scale]
      exact mul_le_mul_of_nonneg_left
        (hm _ (ht z (closedBall_subset_ball (by norm_num) hz))).2.le (sq_nonneg s))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, mul_pow] at hb
  have hbad := hd.trans hb
  linarith only [hbad, mul_lt_mul_of_pos_left ha (sq_pos_of_pos hs0)]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_test))
run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_recovery))

end DifferentialGeometry.PDE.RicciFlow
end
