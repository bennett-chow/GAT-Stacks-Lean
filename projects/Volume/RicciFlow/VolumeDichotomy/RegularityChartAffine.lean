/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Ordinary energy under a fixed affine chart normalization -/
noncomputable section
open Set MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal
namespace RicciFlow.VolumeDichotomy

/-- Exact nonnegative change of variables from a genuine spatial ball to the
unit ball. The finite positive Jacobian is independent of the scalar function. -/
theorem lintegral_affine_unitBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
    (c : E) {R : ℝ} (hR : 0 < R) (e : E → ℝ≥0∞) (he : Measurable e) :
    (∫⁻ z in ball (0 : E) 1, e (c+R • z)) =
      ENNReal.ofReal |(R^(Module.finrank ℝ E))⁻¹| * ∫⁻ y in ball c R, e y := by
  let H : E ≃ₜ E := (Homeomorph.smul (Units.mk0 R hR.ne')).trans (Homeomorph.addLeft c)
  have hH (z : E) : H z = c+R • z := rfl
  have hp : H ⁻¹' ball c R = ball (0 : E) 1 := by
    ext z
    change (c+R • z ∈ ball c R) ↔ z ∈ ball (0 : E) 1
    simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hR, sub_zero]
    constructor <;> intro hh <;> nlinarith
  have hm : Measure.map H volume =
      ENNReal.ofReal |(R^(Module.finrank ℝ E))⁻¹| • volume := by
    change Measure.map ((fun z : E => c+z) ∘ (fun z : E => R • z)) volume = _
    have ht : Measurable (fun z : E => c+z) := (continuous_const.add continuous_id).measurable
    have hs : Measurable (fun z : E => R • z) := (continuous_const.smul continuous_id).measurable
    rw [← Measure.map_map ht hs,
      map_addHaar_smul volume hR.ne', Measure.map_smul _ ht.aemeasurable,
      map_add_left_eq_self]
  have hmr : Measure.map H (volume.restrict (ball (0 : E) 1)) =
      ENNReal.ofReal |(R^(Module.finrank ℝ E))⁻¹| • volume.restrict (ball c R) := by
    have ht := H.toMeasurableEquiv.restrict_map volume (ball c R)
    change (Measure.map (H : E → E) volume).restrict (ball c R) =
      Measure.map (H : E → E) (volume.restrict (H ⁻¹' ball c R)) at ht
    rw [hp, hm, Measure.restrict_smul] at ht
    exact ht.symm
  calc
    _ = ∫⁻ y, e y ∂Measure.map H (volume.restrict (ball (0 : E) 1)) := by
      rw [lintegral_map he H.continuous.measurable]
      rfl
    _ = _ := by rw [hmr, lintegral_smul_measure, smul_eq_mul]

end RicciFlow.VolumeDichotomy
