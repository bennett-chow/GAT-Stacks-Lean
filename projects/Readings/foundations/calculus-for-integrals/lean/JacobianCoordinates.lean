/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Substitution on an open chart and the determinant of a coordinate shear.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e · Lean 4.35.0-rc3. -/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace RicciFlow.Analysis.JacobianCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

-- BEGIN READER smooth_coordinate_integral
theorem smooth_coordinate_integral (μ : Measure E) [IsAddHaarMeasure μ]
    (F : OpenPartialHomeomorph E E) (J : E → E →L[ℝ] E)
    (hJ : ∀ x ∈ F.source, HasFDerivAt F (J x) x) (f : E → ℝ) :
    ∫ y in F.target, f y ∂μ = ∫ x in F.source, |(J x).det| * f (F x) ∂μ := by
  exact integral_target_eq_integral_abs_det_fderiv_smul μ hJ f
-- END READER smooth_coordinate_integral

-- BEGIN READER nonnegative_coordinate_integral
theorem nonnegative_coordinate_integral (μ : Measure E) [IsAddHaarMeasure μ]
    (F : OpenPartialHomeomorph E E) (J : E → E →L[ℝ] E)
    (hJ : ∀ x ∈ F.source, HasFDerivAt F (J x) x) (f : E → ℝ≥0∞) :
    ∫⁻ y in F.target, f y ∂μ =
      ∫⁻ x in F.source, ENNReal.ofReal |(J x).det| * f (F x) ∂μ := by
  rw [← PartialEquiv.image_source_eq_target F.toPartialEquiv]
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul μ F.open_source.measurableSet
    (fun x hx => (hJ x hx).hasFDerivWithinAt) F.injOn f
-- END READER nonnegative_coordinate_integral

/-- Keep the first coordinate and stretch the second by a factor depending on the first. -/
noncomputable def chart (p : ℝ × ℝ) : ℝ × ℝ := (p.1, Real.exp p.1 * p.2)

/-- Undo the moving vertical stretch on the plane. -/
noncomputable def unchart (q : ℝ × ℝ) : ℝ × ℝ := (q.1, Real.exp (-q.1) * q.2)

-- BEGIN READER stretch_inverse
theorem stretch_inverse (p : ℝ × ℝ) :
    unchart (chart p) = p ∧ chart (unchart p) = p := by
  simp [chart, unchart, Real.exp_neg]
-- END READER stretch_inverse

open ContinuousLinearMap

-- BEGIN READER stretch_differential
theorem stretch_differential (p : ℝ × ℝ) :
    HasFDerivAt chart
      ((fst ℝ ℝ ℝ).prod
        ((Real.exp p.1 * p.2) • fst ℝ ℝ ℝ + Real.exp p.1 • snd ℝ ℝ ℝ)) p := by
  have h₁ : HasFDerivAt (fun x : ℝ × ℝ => Real.exp x.1)
      (Real.exp p.1 • fst ℝ ℝ ℝ) p := by
    simpa only [Function.comp_def] using!
      (Real.hasDerivAt_exp p.1).comp_hasFDerivAt p (hasFDerivAt_fst (p := p))
  have h₂ := h₁.mul (hasFDerivAt_snd (p := p))
  have h : p.2 • (Real.exp p.1 • fst ℝ ℝ ℝ) = (Real.exp p.1 * p.2) • fst ℝ ℝ ℝ := by
    rw [smul_smul, mul_comm]
  rw [h, add_comm] at h₂
  exact (hasFDerivAt_fst (p := p)).prodMk h₂
-- END READER stretch_differential

-- BEGIN READER stretch_determinant
theorem stretch_determinant (x y : ℝ) :
    Matrix.det (!![1, 0; Real.exp x * y, Real.exp x] : Matrix (Fin 2) (Fin 2) ℝ) =
      Real.exp x := by
  simp [Matrix.det_fin_two]
-- END READER stretch_determinant

-- BEGIN READER area_of_stretched_rectangle
theorem area_of_stretched_rectangle :
    volume (chart '' (Set.Ioo 0 (Real.log 2) ×ˢ Set.Ioo 0 1)) = 1 := by
  let U := Set.Ioo (0 : ℝ) (Real.log 2)
  have himage : chart '' (U ×ˢ Set.Ioo 0 1) = regionBetween 0 Real.exp U := by
    ext q
    constructor
    · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      change x ∈ U ∧ 0 < Real.exp x * y ∧ Real.exp x * y < Real.exp x
      exact ⟨hx, mul_pos (Real.exp_pos _) hy.1, mul_lt_of_lt_one_right (Real.exp_pos _) hy.2⟩
    · rintro ⟨hx,hl,hu⟩
      refine ⟨(q.1,q.2 / Real.exp q.1),⟨hx,div_pos hl (Real.exp_pos _),?_⟩,?_⟩
      · exact (div_lt_one (Real.exp_pos _)).2 hu
      · ext <;> simp [chart, mul_div_cancel₀ _ (Real.exp_ne_zero _)]
  change volume.prod volume (chart '' (U ×ˢ Set.Ioo 0 1)) = 1
  rw [himage, volume_regionBetween_eq_integral]
  · have h : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    simp only [sub_zero]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h, integral_exp,
      Real.exp_log (by norm_num), Real.exp_zero]
    norm_num
  · exact integrableOn_zero
  · exact (Real.continuous_exp.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  · exact measurableSet_Ioo
  · exact fun x _ => (Real.exp_pos x).le
-- END READER area_of_stretched_rectangle

end RicciFlow.Analysis.JacobianCoordinates
