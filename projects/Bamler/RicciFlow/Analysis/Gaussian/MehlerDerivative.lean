/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.Mehler
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # The actual spatial differential commutes with Mehler averaging -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiate the explicit integral with one common derivative bound.
The derivative is the actual Frechet differential of the original input. -/
theorem hasFDerivAt_mehler {h : E → F} (hh : ContDiff ℝ 1 h)
    {B D : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    (t : ℝ) (x : E) :
    HasFDerivAt (mehler h t) (Real.exp (-t) • mehler (fderiv ℝ h) t x) x := by
  let a := Real.exp (-t)
  let b := Real.sqrt (1 - Real.exp (-2 * t))
  have hd (z y : E) : HasFDerivAt (fun z => h (a • z + b • y))
      (a • fderiv ℝ h (a • z + b • y)) z := by
    have hg := (hh.differentiable (by simp) (a • z + b • y)).hasFDerivAt
    have ha := ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul a).add_const (b • y)
    simpa only [Function.comp_def, Pi.smul_apply, id_eq, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_id] using hg.comp z ha
  have hdf : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by simp)
  have hm : AEStronglyMeasurable
      (fun y : E => a • fderiv ℝ h (a • x + b • y)) (stdGaussian E) := by
    exact ((hdf.comp (show Continuous (fun y : E => a • x + b • y) by
      fun_prop)).const_smul a).aestronglyMeasurable
  have hi := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := stdGaussian E) (s := Set.univ) (x₀ := x)
    (F := fun z y => h (a • z + b • y))
    (F' := fun z y => a • fderiv ℝ h (a • z + b • y))
    (bound := fun _ => a * D) (Filter.univ_mem)
    (Eventually.of_forall fun z => (hh.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_mehler_integrand hh.continuous hB t x)
    hm
    (Eventually.of_forall fun y z _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hD _) (Real.exp_pos _).le)
    (integrable_const _) (Eventually.of_forall fun y z _ => hd z y)
  change HasFDerivAt (fun z => ∫ y, h (a • z + b • y) ∂stdGaussian E)
    (a • ∫ y, fderiv ℝ h (a • x + b • y) ∂stdGaussian E) x
  simpa only [integral_smul] using hi

/-- The exact spatial commutation identity, with the factor exp(-t). -/
theorem fderiv_mehler {h : E → F} (hh : ContDiff ℝ 1 h)
    {B D : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    (t : ℝ) (x : E) :
    fderiv ℝ (mehler h t) x = Real.exp (-t) • mehler (fderiv ℝ h) t x :=
  (hasFDerivAt_mehler hh hB hD t x).fderiv

end RicciFlow.Analysis.Gaussian
