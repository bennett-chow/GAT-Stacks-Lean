/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRadial

/-! # Quantitative mean bound for a real planar trace -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The planar Laplacian of c times the squared norm is 4c.
The estimate includes every radius in the closed unit interval. -/
def nativeDiscSubmeanContract : Prop :=
  ∀ (W : ℂ → ℝ) (R c : ℝ), 1 < R → ContDiffOn ℝ 2 W (ball 0 R) →
    let H := fderiv ℝ (fderiv ℝ W)
    (∀ z ∈ closedBall (0 : ℂ) 1, 4 * c ≤ H z 1 1 + H z Complex.I Complex.I) →
    ∀ r ∈ Icc (0 : ℝ) 1, W 0 + c * r ^ 2 ≤ Real.circleAverage W 0 r

open Real

private theorem circle_scale_derivative (W : ℂ → ℝ) (R r : ℝ)
    (hw : ContDiffOn ℝ 2 W (ball 0 R)) (hr : r ∈ Ioo (-R) R) :
    ∃ d : ℝ, HasDerivAt (circleAverage W 0) d r ∧
      r * d = circleAverage (fun z => fderiv ℝ W z z) 0 r := by
  let w := circleMap 0 1
  have hc : Continuous w := continuous_circleMap _ _
  have he (s θ : ℝ) : circleMap 0 s θ = s • w θ := by
    simp [w, circleMap, Complex.real_smul]
  let Z := fun p : ℝ × ℝ => p.1 • w p.2
  have hz : Continuous Z := continuous_fst.smul (hc.comp continuous_snd)
  have hm : MapsTo Z (Ioo (-R) R ×ˢ Icc 0 (2 * π)) (ball 0 R) := by
    rintro ⟨s, θ⟩ ⟨hs, _⟩
    change s • w θ ∈ ball (0 : ℂ) R
    rw [← he, mem_ball, dist_zero_right, norm_circleMap_zero]
    exact abs_lt.mpr hs
  let D := fun (s θ : ℝ) => fderiv ℝ W (s • w θ) (w θ)
  have hd := hw.continuousOn_fderiv_of_isOpen isOpen_ball (by decide)
  have h := native_disc_parameter (Ioo (-R) R) 0 (2 * π) (fun t θ => W (t • w θ)) D
    isOpen_Ioo two_pi_pos.le (hw.continuousOn.comp hz.continuousOn hm)
    ((hd.comp hz.continuousOn hm).clm_apply (hc.comp continuous_snd).continuousOn)
    (by
      intro t ht θ hθ
      have hi := hm (show (t, θ) ∈ Ioo (-R) R ×ˢ Icc 0 (2 * π) from ⟨ht, hθ⟩)
      have hv : HasDerivAt (fun s : ℝ => s • w θ) (w θ) t := by
        simpa only [one_smul] using (hasDerivAt_id' t).smul_const (w θ)
      exact ((hw.contDiffAt (isOpen_ball.mem_nhds hi)).differentiableAt
        (by decide)).hasFDerivAt.comp_hasDerivAt t hv) r hr
  refine ⟨(2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, D r θ, ?_, ?_⟩
  · change HasDerivAt (fun s => circleAverage W 0 s) _ r
    simp_rw [circleAverage_def, he, smul_eq_mul]
    exact h.const_mul _
  · simp only [circleAverage_def, smul_eq_mul]
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [he, D, map_smul, smul_eq_mul]

private theorem lower_quadratic (A : ℝ → ℝ) (c : ℝ)
    (hc : ContinuousOn A (Icc 0 1))
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, HasDerivAt A d s ∧ 2 * c * s ≤ d) :
    ∀ r ∈ Icc (0 : ℝ) 1, A 0 + c * r ^ 2 ≤ A r := by
  let G := fun s => A s - c * s ^ 2
  have he (s : ℝ) (hs : s ∈ interior (Icc (0 : ℝ) 1)) :
      ∃ d : ℝ, HasDerivAt G d s ∧ 0 ≤ d := by
    rw [interior_Icc] at hs
    obtain ⟨d, h, hle⟩ := hd s hs
    refine ⟨d - 2 * c * s, ?_, sub_nonneg.mpr hle⟩
    refine (h.sub (((hasDerivAt_id' s).pow 2).const_mul c)).congr_deriv ?_
    ring
  have hm : MonotoneOn G (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hc.sub (by fun_prop)) ?_ ?_
    · intro s hs
      obtain ⟨_, h, _⟩ := he s hs
      exact h.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨_, h, hd'⟩ := he s hs
      rwa [h.deriv]
  intro r hr
  have h := hm (left_mem_Icc.mpr zero_le_one) hr hr.1
  simp only [G, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at h
  exact le_sub_iff_add_le.mp h

private theorem flux_floor (W : ℂ → ℝ) (R c : ℝ) (hr : 1 < R)
    (hw : ContDiffOn ℝ 2 W (ball 0 R))
    (hl : ∀ z ∈ closedBall (0 : ℂ) 1, 4 * c ≤
      fderiv ℝ (fderiv ℝ W) z 1 1 + fderiv ℝ (fderiv ℝ W) z Complex.I Complex.I) :
    ∀ r ∈ Icc (0 : ℝ) 1,
      2 * c * r ^ 2 ≤ circleAverage (fun z => fderiv ℝ W z z) 0 r := by
  let F := fderiv ℝ W
  let d := fun z => fderiv ℝ F z 1 1 + fderiv ℝ F z Complex.I Complex.I
  have hf : ContDiffOn ℝ 1 F (ball 0 R) := hw.fderiv_of_isOpen isOpen_ball (by decide)
  have hd := native_disc_radial F R hr hf
  have ht := hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hc : ContinuousOn d (ball 0 R) :=
    ((ht.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      ((ht.clm_apply continuousOn_const).clm_apply continuousOn_const)
  have ha := lower_quadratic (circleAverage (fun z => F z z) 0) (2 * c)
    (fun r h => (hd r h).continuousAt.continuousWithinAt) (by
      intro s hs
      have hm : sphere (0 : ℂ) |s| ⊆ closedBall 0 1 :=
        sphere_subset_closedBall.trans (closedBall_subset_closedBall (by
          rw [abs_of_pos hs.1]
          exact hs.2.le))
      have hi := (hc.mono (hm.trans (closedBall_subset_ball hr))).circleIntegrable'
      have h := circleAverage_mono (circleIntegrable_const (4 * c) 0 s)
        hi (fun z hz => hl z (hm hz))
      rw [circleAverage_const] at h
      refine ⟨s * circleAverage d 0 s, hd s (Ioo_subset_Icc_self hs), ?_⟩
      linarith only [mul_le_mul_of_nonneg_left h hs.1.le])
  simpa only [circleAverage_zero, map_zero, zero_add] using ha

/-- Integrate the lower bound first into the radial flux, then
into the circle value. Only compare derivatives at positive radii. -/
theorem native_disc_submean : nativeDiscSubmeanContract := by
  intro W R c hr hw H h
  have hc : ContinuousOn (circleAverage W 0) (Icc (0 : ℝ) 1) := by
    apply ContinuousOn.circleAverage _ (fun _ ht => ht.1)
    exact hw.continuousOn.mono fun _ hz => mem_ball.mpr
      (by rw [dist_eq_norm]; exact hz.2.trans_lt hr)
  have he := lower_quadratic _ c hc (by
    intro s hs
    obtain ⟨d, hd, hd'⟩ := circle_scale_derivative W R s hw
      ⟨by linarith [hs.1], hs.2.trans hr⟩
    refine ⟨d, hd, (mul_le_mul_iff_right₀ hs.1).mp ?_⟩
    rw [hd']
    linarith only [flux_floor W R c hr hw h s (Ioo_subset_Icc_self hs)])
  simpa only [circleAverage_zero] using he

end DifferentialGeometry.PDE.RicciFlow
end
