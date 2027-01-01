/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscParameter

/-! # Angular divergence on a closed disc -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Differentiate the radial component of a real covector
against the circle. The result also holds at zero. -/
def nativeDiscRadialContract : Prop :=
  ∀ (F : ℂ → ℂ →L[ℝ] ℝ) (R : ℝ), 1 < R → ContDiffOn ℝ 1 F (ball 0 R) →
    let d := fun z => fderiv ℝ F z 1 1 + fderiv ℝ F z Complex.I Complex.I
    ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun s => Real.circleAverage (fun z => F z z) 0 s)
      (r * Real.circleAverage d 0 r) r

open Complex
open Real

private theorem quarter_trace (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (z : ℂ) :
    B z z + B (z * I) (z * I) = ‖z‖ ^ 2 * (B 1 1 + B I I) := by
  have he : z = z.re • (1 : ℂ) + z.im • I := by
    apply Complex.ext <;> simp
  have hi : z * I = (-z.im) • (1 : ℂ) + z.re • I := by
    apply Complex.ext <;> simp
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by linarith only [sq_norm_sub_sq_re z]
  rw [hi, hn]
  conv_lhs => lhs; rw [he]
  simp only [map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]
  ring

private def rot (θ : ℝ) := circleMap 0 1 θ

private theorem rot_norm (θ : ℝ) : ‖rot θ‖ = 1 := by simp [rot]

private theorem circle_scaled (r θ : ℝ) : circleMap 0 r θ = r • rot θ := by
  simp [rot, circleMap, Complex.real_smul]

private theorem rot_diff (θ : ℝ) : HasDerivAt rot (rot θ * I) θ :=
  hasDerivAt_circleMap _ _ _

private theorem rot_in {r R : ℝ} (hr : r ∈ Ioo (-R) R) (θ : ℝ) :
    r • rot θ ∈ ball (0 : ℂ) R := by
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, rot_norm, mul_one]
  exact abs_lt.mpr hr

private def fluxD (F : ℂ → ℂ →L[ℝ] ℝ) (r θ : ℝ) :=
  fderiv ℝ F (r • rot θ) (rot θ) (r • rot θ) + F (r • rot θ) (rot θ)

private def planeD (F : ℂ → ℂ →L[ℝ] ℝ) (z : ℂ) :=
  fderiv ℝ F z 1 1 + fderiv ℝ F z I I

private theorem flux_angular (F : ℂ → ℂ →L[ℝ] ℝ) (r θ : ℝ)
    (h : DifferentiableAt ℝ F (r • rot θ)) :
    HasDerivAt (fun s => F (r • rot s) (rot s * I))
      (r * planeD F (r • rot θ) - fluxD F r θ) θ := by
  have ht : HasDerivAt (fun s => rot s * I) (-(rot θ)) θ := by
    simpa only [mul_assoc, I_mul_I, mul_neg, mul_one] using (rot_diff θ).mul_const I
  have hs := h.hasFDerivAt.comp_hasDerivAt θ ((rot_diff θ).const_smul r)
  refine (hs.clm_apply ht).congr_deriv ?_
  have hq := quarter_trace (fderiv ℝ F (r • rot θ)) (rot θ)
  rw [rot_norm, one_pow, one_mul] at hq
  simp only [Function.comp_apply, planeD, fluxD, map_smul, smul_apply, Pi.smul_apply,
    smul_eq_mul, map_neg]
  rw [← hq]
  ring

private theorem fluxD_cont (F : ℂ → ℂ →L[ℝ] ℝ) (R : ℝ)
    (hf : ContDiffOn ℝ 1 F (ball 0 R)) :
    ContinuousOn (Function.uncurry (fluxD F)) (Ioo (-R) R ×ˢ Icc 0 (2 * π)) := by
  have hw : Continuous (fun p : ℝ × ℝ => rot p.2) :=
    (continuous_circleMap _ _).comp continuous_snd
  have hz := continuous_fst.smul hw
  have hm : MapsTo (fun p : ℝ × ℝ => p.1 • rot p.2) (Ioo (-R) R ×ˢ Icc 0 (2 * π))
      (ball 0 R) := fun _ hp => rot_in hp.1 _
  have hd := (hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp hz.continuousOn hm
  exact ((hd.clm_apply hw.continuousOn).clm_apply hz.continuousOn).add
    ((hf.continuousOn.comp hz.continuousOn hm).clm_apply hw.continuousOn)

private theorem angle_trace_cont (F : ℂ → ℂ →L[ℝ] ℝ) (R r : ℝ)
    (hf : ContDiffOn ℝ 1 F (ball 0 R)) (hr : r ∈ Ioo (-R) R) :
    Continuous (fun θ => planeD F (r • rot θ)) := by
  have hw : Continuous (fun θ => r • rot θ) := (continuous_circleMap 0 1).const_smul r
  have hd := (hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp_continuous hw
    (rot_in hr)
  have ht : Continuous (fun θ => planeD F (r • rot θ)) :=
    ((hd.clm_apply continuous_const).clm_apply continuous_const).add
      ((hd.clm_apply continuous_const).clm_apply continuous_const)
  exact ht

private theorem cancel_period (A B P : ℝ → ℝ) (r : ℝ)
    (ha : Continuous A) (hb : ContinuousOn B (Icc 0 (2 * π))) (hp : P (2 * π) = P 0)
    (hd : ∀ θ, HasDerivAt P (r * A θ - B θ) θ) :
    (∫ θ in (0 : ℝ)..2 * π, B θ) = r * ∫ θ in (0 : ℝ)..2 * π, A θ := by
  have h₁ := (ha.const_mul r).intervalIntegrable (μ := volume) 0 (2 * π)
  have h₂ := hb.intervalIntegrable_of_Icc (μ := volume) two_pi_pos.le
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := P) (f' := fun θ => r * A θ - B θ) (fun θ _ => hd θ)
    (show IntervalIntegrable (fun θ => r * A θ - B θ) volume 0 (2 * π) from h₁.sub h₂)
  rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul, hp,
    sub_self] at h
  exact (sub_eq_zero.mp h).symm

private theorem flux_integral (F : ℂ → ℂ →L[ℝ] ℝ) (R r : ℝ)
    (hf : ContDiffOn ℝ 1 F (ball 0 R)) (hr : r ∈ Ioo (-R) R) :
    (∫ θ in (0 : ℝ)..2 * π, fluxD F r θ) =
      r * ∫ θ in (0 : ℝ)..2 * π, planeD F (circleMap 0 r θ) := by
  simp_rw [circle_scaled]
  refine cancel_period (fun θ => planeD F (r • rot θ)) (fluxD F r)
    (fun θ => F (r • rot θ) (rot θ * I)) r
    (angle_trace_cont F R r hf hr) ?_ ?_ ?_
  · exact (fluxD_cont F R hf).comp (f := fun θ : ℝ => (r, θ))
      (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨hr, h⟩)
  · have hp : rot (2 * π) = rot 0 := by
      simpa only [rot, zero_add] using periodic_circleMap (0 : ℂ) 1 0
    rw [hp]
  · intro θ
    have hm := rot_in hr θ
    exact flux_angular F r θ ((hf.contDiffAt (isOpen_ball.mem_nhds hm)).differentiableAt
      one_ne_zero)

private theorem radial_integral (F : ℂ → ℂ →L[ℝ] ℝ) (R r : ℝ)
    (hf : ContDiffOn ℝ 1 F (ball 0 R)) (hr : r ∈ Ioo (-R) R) :
    HasDerivAt (fun s => ∫ θ in (0 : ℝ)..2 * π, F (s • rot θ) (s • rot θ))
      (∫ θ in (0 : ℝ)..2 * π, fluxD F r θ) r := by
  refine native_disc_parameter _ 0 (2 * π) (fun s θ => F (s • rot θ) (s • rot θ))
    (fluxD F) isOpen_Ioo two_pi_pos.le ?_ (fluxD_cont F R hf) ?_ r hr
  · have hw : Continuous (fun p : ℝ × ℝ => rot p.2) :=
      (continuous_circleMap _ _).comp continuous_snd
    have hz : Continuous (fun p : ℝ × ℝ => p.1 • rot p.2) := continuous_fst.smul hw
    exact (hf.continuousOn.comp hz.continuousOn (fun _ h => rot_in h.1 _)).clm_apply
      hz.continuousOn
  · intro t ht θ _
    have hv : HasDerivAt (fun s : ℝ => s • rot θ) (rot θ) t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const (rot θ)
    have hm := rot_in ht θ
    have hd := (hf.contDiffAt (isOpen_ball.mem_nhds hm)).differentiableAt one_ne_zero
    exact (hd.hasFDerivAt.comp_hasDerivAt t hv).clm_apply hv

/-- Cancel the derivative of the rotating tangent before
integrating in the radius. This calculation never divides by r. -/
theorem native_disc_radial : nativeDiscRadialContract := by
  intro F R hR hf d r hr
  have hi : r ∈ Ioo (-R) R := ⟨by linarith [hr.1], hr.2.trans_lt hR⟩
  have hd := radial_integral F R r hf hi
  rw [flux_integral F R r hf hi] at hd
  have h := hd.const_mul ((2 * π)⁻¹)
  simp only [circleAverage_def, smul_eq_mul]
  rw [mul_left_comm]
  simp_rw [circle_scaled]
  simpa only [circle_scaled, planeD, d] using h

end DifferentialGeometry.PDE.RicciFlow
end
