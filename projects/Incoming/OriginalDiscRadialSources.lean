/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRadial
import OriginalDiscParameterSources

/-! # Radial differentiation of the mean defect -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- A real dilation of the vector uses exactly the same area
average as the trace comparison. -/
def nativeDiscDilationContract : Prop :=
  ∀ (W : ℂ → ℝ) (R : ℝ), 1 < R → ContDiffOn ℝ 2 W (ball 0 R) →
    let H := fderiv ℝ (fderiv ℝ W)
    let d := fun z => H z 1 1 + H z Complex.I Complex.I
    HasDerivAt (fun s : ℝ => nativeDiscMean (fun z => W (s • z)) - W 0)
      (nativeDiscMean (fun z => (1 - ‖z‖ ^ 2) * d z) / 2) 1

open Real

private theorem flux_parts (A D : ℝ → ℝ) (h0 : A 0 = 0)
    (hc : ContinuousOn D (Icc 0 1))
    (hd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt A (r * D r) r) :
    (∫ r in (0 : ℝ)..1, 2 * r * A r) =
      (∫ r in (0 : ℝ)..1, 2 * r * ((1 - r ^ 2) * D r)) / 2 := by
  have ha : ContinuousOn A (Icc 0 1) := fun r hr =>
    (hd r hr).continuousAt.continuousWithinAt
  let f := fun r => 2 * r * ((1 - r ^ 2) * D r) / 2
  let g := fun r => 2 * r * A r
  have hi : ContinuousOn f (Icc 0 1) := by unfold f; fun_prop
  have hj : ContinuousOn g (Icc 0 1) := by unfold g; fun_prop
  have hf := hi.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hg := hj.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have he : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => (1 - s ^ 2) * A s)
      (f r - g r) r := by
    rw [uIcc_of_le zero_le_one]
    intro r hr
    refine ((((hasDerivAt_id' r).pow 2).const_sub 1).mul (hd r hr)).congr_deriv ?_
    unfold f g
    simp only [Pi.pow_apply]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt he (hf.sub hg)
  rw [intervalIntegral.integral_sub hf hg, h0] at h
  simp only [one_pow, sub_self, zero_mul, mul_zero] at h
  rw [← intervalIntegral.integral_div]
  exact (sub_eq_zero.mp h).symm

private theorem flux_area (F : ℂ → ℂ →L[ℝ] ℝ) (R : ℝ) (hr : 1 < R)
    (hf : ContDiffOn ℝ 1 F (ball 0 R)) :
    let d := fun z => fderiv ℝ F z 1 1 + fderiv ℝ F z Complex.I Complex.I
    nativeDiscMean (fun z => F z z) =
      nativeDiscMean (fun z => (1 - ‖z‖ ^ 2) * d z) / 2 := by
  intro d
  have hh := hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hc : ContinuousOn d (ball 0 R) :=
    ((hh.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      ((hh.clm_apply continuousOn_const).clm_apply continuousOn_const)
  have ht : ContinuousOn (circleAverage d 0) (Icc (0 : ℝ) 1) := by
    apply ContinuousOn.circleAverage _ (fun _ h => h.1)
    exact hc.mono fun _ hz => mem_ball.mpr
      (by rw [dist_eq_norm]; exact hz.2.trans_lt hr)
  unfold nativeDiscMean
  rw [flux_parts _ _ (by simp) ht (native_disc_radial F R hr hf)]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  simp only
  congr 1
  change (1 - r ^ 2) • circleAverage d 0 r = _
  rw [← circleAverage_fun_smul]
  apply circleAverage_congr_sphere
  intro z hz
  rw [mem_sphere_iff_norm, sub_zero] at hz
  simp only [hz, sq_abs, smul_eq_mul]

private theorem disc_scale (W : ℂ → ℝ) (R : ℝ) (hr : 1 < R)
    (hw : ContDiffOn ℝ 2 W (ball 0 R)) :
    HasDerivAt (fun s : ℝ => nativeDiscMean (fun z => W (s • z)))
      (nativeDiscMean (fun z => fderiv ℝ W z z)) 1 := by
  let V := Ioo (-R) R
  let U := V ×ˢ closedBall (0 : ℂ) 1
  let P := fun p : ℝ × ℂ => p.1 • p.2
  have hm : MapsTo P U (ball 0 R) := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    change s • z ∈ ball (0 : ℂ) R
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have h : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
    exact (mul_le_of_le_one_right (abs_nonneg _) h).trans_lt (abs_lt.mpr hs)
  have hc : Continuous P := continuous_fst.smul continuous_snd
  have hd := hw.continuousOn_fderiv_of_isOpen isOpen_ball (by decide)
  have h := native_disc_derivative V (fun s z => W (s • z))
    (fun s z => fderiv ℝ W (s • z) z) isOpen_Ioo
    (hw.continuousOn.comp hc.continuousOn hm)
    ((hd.comp hc.continuousOn hm).clm_apply continuous_snd.continuousOn)
    (by
      intro t ht z hz
      have hi := hm (show (t, z) ∈ U from ⟨ht, hz⟩)
      have hv : HasDerivAt (fun s : ℝ => s • z) z t := by
        simpa only [one_smul] using (hasDerivAt_id' t).smul_const z
      exact ((hw.contDiffAt (isOpen_ball.mem_nhds hi)).differentiableAt
        (by decide)).hasFDerivAt.comp_hasDerivAt t hv)
    1 ⟨by linarith, hr⟩
  simpa only [one_smul] using h

/-- Radial stationarity uses the weight that vanishes at the
outer circle and the radial flux that vanishes at the origin. -/
theorem native_disc_dilation : nativeDiscDilationContract := by
  intro W R hr hw H d
  have hf : ContDiffOn ℝ 1 (fderiv ℝ W) (ball 0 R) :=
    hw.fderiv_of_isOpen isOpen_ball (by decide)
  exact ((disc_scale W R hr hw).sub_const (W 0)).congr_deriv (flux_area _ R hr hf)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_dilation))

end DifferentialGeometry.PDE.RicciFlow
end
