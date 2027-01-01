/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAverages

/-! # Radial and angular jets in a complex parameter -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- In the chart centered at unit dilation, the first order
terms in the two real second derivatives have opposite signs. -/
def nativeRadialTraceContract : Prop :=
  ∀ (P : ℂ → ℝ) (τ : ℝ), ContDiffAt ℝ 2 P 0 →
    (∀ t : ℝ, P (Complex.exp (t * Complex.I) - 1) = P 0) →
    let b := fun t : ℝ => P ((Real.exp (t - τ) : ℂ) - 1)
    let Q := fderiv ℝ (fderiv ℝ P) 0
    HasDerivAt b (fderiv ℝ P 0 1) τ ∧
    HasDerivAt (deriv b) (Q 1 1 + Q Complex.I Complex.I) τ

open Complex

private theorem path_second (P : ℂ → ℝ) (hP : ContDiffAt ℝ 2 P 0)
    (a d : ℝ → ℂ) (s : ℝ) (k : ℂ) (ha : a s = 0)
    (hd : ∀ t, HasDerivAt a (d t) t) (hk : HasDerivAt d k s) :
    let Q := fderiv ℝ (fderiv ℝ P) 0
    HasDerivAt (fun t => P (a t)) (fderiv ℝ P 0 (d s)) s ∧
    HasDerivAt (deriv (fun t => P (a t))) (Q (d s) (d s) + fderiv ℝ P 0 k) s := by
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ P) 0 := hP.fderiv_right (by norm_num)
  have h₂ := (h₁.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
    s (hd s) ha.symm
  have h₃ := h₂.clm_apply hk
  rw [Function.comp_apply, ha] at h₃
  refine ⟨(hP.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    s (hd s) ha.symm, h₃.congr_of_eventuallyEq ?_⟩
  have ht : Tendsto a (𝓝 s) (𝓝 0) := ha ▸ (hd s).continuousAt.tendsto
  filter_upwards [ht.eventually (hP.eventually (by norm_num))] with t h
  exact ((h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hd t)).deriv

private theorem angle_trace (P : ℂ → ℝ) (hP : ContDiffAt ℝ 2 P 0)
    (hrot : ∀ t : ℝ, P (exp (t * I) - 1) = P 0) :
    fderiv ℝ (fderiv ℝ P) 0 I I = fderiv ℝ P 0 1 := by
  let a := fun t : ℝ => exp (t * I) - 1
  let d := fun t : ℝ => exp (t * I) * I
  have he (t : ℝ) : HasDerivAt (fun r : ℝ => exp (r * I)) (d t) t := by
    simpa [d] using (((hasDerivAt_id' t).ofReal_comp.mul_const I).cexp)
  have hd (t : ℝ) : HasDerivAt a (d t) t := (he t).sub_const _
  have hk : HasDerivAt d (-1) 0 := by simpa [d] using (he 0).mul_const I
  have hj := (path_second P hP a d 0 (-1) (by simp [a]) hd hk).2
  rw [show (fun t => P (a t)) = fun _ => P 0 from funext hrot] at hj
  have hh := hj.deriv
  apply sub_eq_zero.mp
  simpa [d, sub_eq_add_neg] using hh.symm

/-- The angular path has acceleration −1 while the real
dilation has acceleration 1 at the base parameter. -/
theorem native_radial_trace : nativeRadialTraceContract := by
  intro P τ hP hrot b Q
  let a := fun t : ℝ => (Real.exp (t - τ) : ℂ) - 1
  let d := fun t : ℝ => (Real.exp (t - τ) : ℂ)
  have he (t : ℝ) : HasDerivAt d (d t) t := by
    simpa [d] using (((hasDerivAt_id' t).sub_const τ).exp.ofReal_comp)
  have hd (t : ℝ) : HasDerivAt a (d t) t := (he t).sub_const _
  have hj := path_second P hP a d τ (d τ) (by simp [a]) hd (he τ)
  rw [show d τ = 1 by simp [d]] at hj
  refine ⟨hj.1, ?_⟩
  have hs := hj.2
  rw [← angle_trace P hP hrot] at hs
  exact hs

end DifferentialGeometry.PDE.RicciFlow
end
