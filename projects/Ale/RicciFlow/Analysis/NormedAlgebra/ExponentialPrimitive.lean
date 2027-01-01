/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.IntervalIntegralRegularity
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The actual integral of a Banach algebra exponential

The integral is smooth jointly in its endpoint and its algebra parameter. Its
inhomogeneous linear ODE does not require the parameter to be invertible.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace NormedSpace
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
private local instance : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A

/-- The oriented primitive of the actual convergent exponential. -/
def expPrimitive (a : A) (t : ℝ) : A := ∫ s in (0 : ℝ)..t, exp (s • a)

omit [CompleteSpace A] in
@[simp] theorem expPrimitive_zero (a : A) : expPrimitive a 0 = 0 := by
  simp [expPrimitive]

/-- Joint smoothness holds globally, including a zero endpoint or parameter. -/
theorem contDiff_expPrimitive :
    ContDiff ℝ ∞ (fun q : ℝ × A => expPrimitive q.2 q.1) := by
  have he : ContDiff ℝ ∞ (exp : A → A) :=
    (show AnalyticOnNhd ℝ exp univ from fun x _ => exp_analytic x).contDiff
  have hf : ContDiff ℝ ∞ (fun q : (ℝ × A) × ℝ => exp (q.2 • q.1.2)) :=
    he.comp (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))
  exact contDiffOn_univ.mp (contDiffOn_intervalIntegral isOpen_univ isOpen_univ
    hf.contDiffOn contDiffOn_const contDiff_fst.contDiffOn (fun _ _ _ _ => mem_univ _))

/-- The actual integral satisfies the affine linear equation even when the
algebra element has a nontrivial kernel. -/
theorem hasDerivAt_expPrimitive (a : A) (t : ℝ) :
    HasDerivAt (expPrimitive a) (1 + a * expPrimitive a t) t := by
  have hc : Continuous (fun s : ℝ => exp (s • a)) := by
    exact exp_continuous.comp (continuous_id.smul continuous_const)
  have hi : IntervalIntegrable (fun s : ℝ => exp (s • a)) volume 0 t :=
    hc.intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_hs : s ∈ uIcc (0 : ℝ) t) => hasDerivAt_exp_smul_const' a s)
    (continuous_const.mul hc |>.intervalIntegrable 0 t)
  have he' := (ContinuousLinearMap.mul ℝ A a).intervalIntegral_comp_comm hi
  simp only [ContinuousLinearMap.mul_apply'] at he'
  rw [he'] at he
  simp only [zero_smul, exp_zero] at he
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  apply hd.congr_deriv
  change a * expPrimitive a t = exp (t • a) - 1 at he
  rw [he]
  abel

end NormedSpace
