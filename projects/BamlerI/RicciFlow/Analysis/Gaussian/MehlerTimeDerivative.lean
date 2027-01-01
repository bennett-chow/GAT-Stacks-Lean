/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.MehlerDerivative

/-! # Time differentiation of the actual Gaussian affine average -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiation of a Gaussian affine average along two scalar C1 curves.
The derivative has an explicit Gaussian-integrable dominating function. -/
theorem hasDerivAt_affine_average {h : E → F} (hh : ContDiff ℝ 1 h)
    {B D : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    {a b a' b' : ℝ → ℝ} {t : ℝ}
    (ha : ∀ᶠ s in 𝓝 t, HasDerivAt a (a' s) s)
    (hb : ∀ᶠ s in 𝓝 t, HasDerivAt b (b' s) s)
    (ha' : ContinuousAt a' t) (hb' : ContinuousAt b' t) (x : E) :
    Integrable (fun y => fderiv ℝ h (a t • x + b t • y) (a' t • x + b' t • y))
        (stdGaussian E) ∧
      HasDerivAt (fun s => ∫ y, h (a s • x + b s • y) ∂stdGaussian E)
        (∫ y, fderiv ℝ h (a t • x + b t • y) (a' t • x + b' t • y) ∂stdGaussian E) t := by
  have hD0 : 0 ≤ D := (norm_nonneg (fderiv ℝ h 0)).trans (hD 0)
  have hea : ∀ᶠ s in 𝓝 t, ‖a' s‖ < ‖a' t‖ + 1 :=
    ha'.norm.eventually (gt_mem_nhds (lt_add_one _))
  have heb : ∀ᶠ s in 𝓝 t, ‖b' s‖ < ‖b' t‖ + 1 :=
    hb'.norm.eventually (gt_mem_nhds (lt_add_one _))
  let U := {s | HasDerivAt a (a' s) s ∧ HasDerivAt b (b' s) s ∧
    ‖a' s‖ < ‖a' t‖ + 1 ∧ ‖b' s‖ < ‖b' t‖ + 1}
  have hU : U ∈ 𝓝 t := ha.and (hb.and (hea.and heb))
  have hdf := hh.continuous_fderiv (by simp)
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := U) (bound := fun y => D * ((‖a' t‖ + 1) * ‖x‖ + (‖b' t‖ + 1) * ‖y‖)) hU
  · exact Eventually.of_forall fun s =>
      (hh.continuous.comp (show Continuous (fun y : E => a s • x + b s • y) by
        fun_prop)).aestronglyMeasurable
  · exact (integrable_const B).mono'
      (hh.continuous.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun y => hB _)
  · exact ((hdf.comp (show Continuous (fun y : E => a t • x + b t • y) by
      fun_prop)).clm_apply (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun y s hs => by
      apply ((fderiv ℝ h _).le_opNorm _).trans
      apply (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)).trans
      apply mul_le_mul_of_nonneg_left _ hD0
      apply (norm_add_le _ _).trans
      simp only [norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_right hs.2.2.1.le (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hs.2.2.2.le (norm_nonneg _))
  · exact ((integrable_const _).add
      (IsGaussian.integrable_id.norm.const_mul (‖b' t‖ + 1))).const_mul D
  · exact Eventually.of_forall fun y s hs =>
      ((hh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
        ((hs.1.smul_const x).add (hs.2.1.smul_const y)))


private theorem hasDerivAt_sqrt_variance {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => Real.sqrt (1 - Real.exp (-2 * s)))
      (Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t))) t := by
  have hp : 0 < 1 - Real.exp (-2 * t) := by
    have := Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0)
    linarith
  have hd := ((((hasDerivAt_id t).const_mul (-2)).exp).const_sub 1).sqrt hp.ne'
  convert hd using 1 <;> simp only [id_eq]
  field_simp

/-- The actual time derivative of the explicit Mehler integral at every
positive time. The derivative integrand is Gaussian-integrable. -/
theorem hasDerivAt_mehler_time {h : E → F} (hh : ContDiff ℝ 1 h)
    {B D : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    {t : ℝ} (ht : 0 < t) (x : E) :
    Integrable (fun y => fderiv ℝ h
      (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y)
      (-Real.exp (-t) • x +
        (Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t))) • y)) (stdGaussian E) ∧
    HasDerivAt (fun s => mehler h s x)
      (∫ y, fderiv ℝ h
        (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y)
        (-Real.exp (-t) • x +
          (Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t))) • y) ∂stdGaussian E) t := by
  have hp : 0 < 1 - Real.exp (-2 * t) := by
    have := Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0)
    linarith
  apply hasDerivAt_affine_average hh hB hD
    (a := fun s => Real.exp (-s)) (b := fun s => Real.sqrt (1 - Real.exp (-2 * s)))
    (a' := fun s => -Real.exp (-s))
    (b' := fun s => Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s)))
  · exact Eventually.of_forall fun s => by
      simpa only [id_eq, Pi.neg_apply, mul_neg_one] using ((hasDerivAt_id s).neg).exp
  · filter_upwards [eventually_gt_nhds ht] with s hs
    exact hasDerivAt_sqrt_variance hs
  · fun_prop
  · apply ContinuousAt.div (by fun_prop) (by fun_prop)
    exact (Real.sqrt_pos.mpr hp).ne'

end RicciFlow.Analysis.Gaussian

