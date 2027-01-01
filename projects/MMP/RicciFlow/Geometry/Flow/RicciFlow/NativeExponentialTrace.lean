/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import RicciFlow.Geometry.Flow.RicciFlow.NativeTraceMean

/-! # Cancellation in the bounded exponential test -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The same Hessian supplies both lower trace estimates. M and m
are constants at differentiation, later the actual maximum and minimum. -/
def nativeExponentialTraceContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : E → ℝ) (p : E) (P K M m : ℝ), 0 < P → 0 ≤ K → ContDiffAt ℝ 2 u p →
    (∀ v : E,
      let H := fderiv ℝ (fderiv ℝ u) p
      (-K) * ‖v‖ ^ 2 ≤ H v v + H (Complex.I • v) (Complex.I • v) ∧
      H v v + H (Complex.I • v) (Complex.I • v) ≤
        K * Real.exp (P * (u p - m)) * ‖v‖ ^ 2) →
    nativeLowerLineTrace (fun z => -(M - u z)) p ((P + 1) * K) ∧
    nativeLowerLineTrace (fun z => Real.exp (-P * ((M - m) - (M - u z)))) p ((P + 1) * K)

private theorem exponential_square {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {p : E} (hu : ContDiffAt ℝ 2 u p) (v : E) :
    Real.exp (u p) * fderiv ℝ (fderiv ℝ u) p v v ≤
      fderiv ℝ (fderiv ℝ (fun z => Real.exp (u z))) p v v := by
  let F := fun z => Real.exp (u z)
  have he : fderiv ℝ F =ᶠ[𝓝 p] F • fderiv ℝ u := by
    filter_upwards [hu.eventually (by simp)] with z hz
    exact fderiv_exp (hz.differentiableAt (by norm_num))
  have hd := (hu.differentiableAt (by norm_num)).hasFDerivAt.exp
  have hh := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  change _ ≤ fderiv ℝ (fderiv ℝ F) p v v
  rw [he.fderiv_eq, (hd.smul hh.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rw [mul_assoc]
  exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _))

private theorem exponential_cancel {b t a P : ℝ} (hp : 0 < P) (ha : 0 ≤ a)
    (hb : b ≤ a * Real.exp t) :
    -(P + 1) * a ≤ Real.exp (-t) * (-P * b) := by
  have h := mul_le_mul_of_nonneg_left hb (mul_pos hp (Real.exp_pos (-t))).le
  have he : P * Real.exp (-t) * (a * Real.exp t) = P * a := by
    rw [mul_mul_mul_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [he] at h
  linarith only [ha, h]

/-- The normalizing maximum cancels before differentiation.
The lower bound for the exponential uses the upper line trace. -/
theorem native_exponential_trace : nativeExponentialTraceContract := by
  intro E _ _ u p P K M m hp hk hu h
  let T := fderiv ℝ (fderiv ℝ u) p
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  constructor
  · rw [show (fun z => -(M - u z)) = (fun z => u z - M) from funext fun z => neg_sub _ _]
    refine ⟨hu.sub contDiffAt_const, fun v => ?_⟩
    have he : fderiv ℝ (fun z => u z - M) = fderiv ℝ u := funext fun _ => fderiv_sub_const M
    rw [he]
    exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith : -((P + 1) * K) ≤ -K)
      (sq_nonneg _)) (h v).1
  · let F := fun z => (-P) • (u z - m)
    have hf : ContDiffAt ℝ 2 F p := (hu.sub contDiffAt_const).const_smul (-P)
    have he : (fun z => -P * ((M - m) - (M - u z))) = F := by
      ext z
      simp only [F, smul_eq_mul]
      ring
    change nativeLowerLineTrace
      (fun z => Real.exp ((fun w => -P * ((M - m) - (M - u w))) z)) p _
    rw [he]
    refine ⟨hf.exp, fun v => ?_⟩
    have hd' : fderiv ℝ F =ᶠ[𝓝 p] (-P) • fderiv ℝ u := by
      filter_upwards [hu.eventually (by simp)] with z hz
      exact (((hz.differentiableAt (by norm_num)).hasFDerivAt.sub_const m).const_smul (-P)).fderiv
    have he' : fderiv ℝ (fderiv ℝ F) p = (-P) • T := by
      rw [hd'.fderiv_eq, fderiv_const_smul hd]
    refine le_trans ?_ (add_le_add (exponential_square hf v)
      (exponential_square hf (Complex.I • v)))
    rw [he', ← mul_add]
    simp only [smul_apply, smul_eq_mul, ← mul_add]
    have hh := (h v).2
    rw [mul_right_comm] at hh
    have hn : F p = -(P * (u p - m)) := neg_mul P _
    rw [hn, ← neg_mul, mul_assoc]
    exact exponential_cancel hp (mul_nonneg hk (sq_nonneg _)) hh

end DifferentialGeometry.PDE.RicciFlow
end
