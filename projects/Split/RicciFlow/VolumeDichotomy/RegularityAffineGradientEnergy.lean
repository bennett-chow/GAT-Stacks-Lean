/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityChartAffine
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Fixed affine chart normalization preserves finite gradient energy -/
noncomputable section
open Set MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal
namespace RicciFlow.VolumeDichotomy

/-- Exact derivative scaling under the fixed affine normalization of a ball. -/
theorem affine_derivative_norm_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (R : ℝ) {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : E) :
    ‖fderiv ℝ (fun y => f (c+R • y)) z‖ ^ 2 =
      R ^ 2 * ‖fderiv ℝ f (c+R • z)‖ ^ 2 := by
  have ha : HasFDerivAt (fun y : E => c+R • y) (R • ContinuousLinearMap.id ℝ E) z :=
    ((hasFDerivAt_id z).const_smul R).const_add c
  change ‖fderiv ℝ (f ∘ (fun y => c+R • y)) z‖ ^ 2 = _
  rw [((hf.differentiable (by simp) _).hasFDerivAt.comp z ha).fderiv]
  have heq : (fderiv ℝ f (c+R • z)).comp (R • ContinuousLinearMap.id ℝ E) =
      R • fderiv ℝ f (c+R • z) := by
    ext w
    simp
  rw [heq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- No time regularity or coordinate-square moment is needed to transport
finite ordinary gradient energy to the normalized unit ball. -/
theorem affine_spacetime_gradient_energy_lt_top
    {T E : Type*} [MeasurableSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
    (τ : Measure T) (c : E) {R : ℝ} (hR : 0 < R) (f : T → E → ℝ)
    (hf : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (f t))
    (henergy : (∫⁻ t, ∫⁻ y in ball c R,
      ENNReal.ofReal (‖fderiv ℝ (f t) y‖ ^ 2) ∂volume ∂τ) < ⊤) :
    (∫⁻ t, ∫⁻ z in ball (0 : E) 1,
      ENNReal.ofReal (‖fderiv ℝ (fun y => f t (c+R • y)) z‖ ^ 2) ∂volume ∂τ) < ⊤ := by
  let A := ENNReal.ofReal (R ^ 2) * ENNReal.ofReal |(R ^ (Module.finrank ℝ E))⁻¹|
  have hA : A ≠ ⊤ := by finiteness
  have heach (t : T) : (∫⁻ z in ball (0 : E) 1,
      ENNReal.ofReal (‖fderiv ℝ (fun y => f t (c+R • y)) z‖ ^ 2)) =
      A * ∫⁻ y in ball c R, ENNReal.ofReal (‖fderiv ℝ (f t) y‖ ^ 2) := by
    simp_rw [affine_derivative_norm_sq c R (hf t), ENNReal.ofReal_mul (sq_nonneg R)]
    have hmeas : Measurable (fun y => ENNReal.ofReal (‖fderiv ℝ (f t) y‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp (((hf t).continuous_fderiv (by simp)).norm.pow 2).measurable
    have haff := lintegral_affine_unitBall c hR
      (fun y => ENNReal.ofReal (‖fderiv ℝ (f t) y‖ ^ 2)) hmeas
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, haff]
    exact (mul_assoc _ _ _).symm
  simp_rw [heach]
  rw [lintegral_const_mul' A _ hA]
  exact ENNReal.mul_lt_top hA.lt_top henergy

end RicciFlow.VolumeDichotomy
