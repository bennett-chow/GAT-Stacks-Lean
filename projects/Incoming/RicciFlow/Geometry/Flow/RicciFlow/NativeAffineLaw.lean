/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import RicciFlow.Geometry.Flow.RicciFlow.NativeSignedKernel

/-! # Affine image of a density in a complex chart -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The real volume exponent is used for complex dilation. This
identity also applies to unbounded nonnegative densities. -/
def nativeAffineLawContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (η : E → ℝ) (x : E) (c : ℂ), Measurable η → c ≠ 0 →
    let π := ρ.withDensity (fun w => ENNReal.ofReal (η w))
    let D := fun z => (‖c‖ ^ Module.finrank ℝ E)⁻¹ * η (c⁻¹ • (z - x))
    π.map (fun w => x + c • w) = ρ.withDensity (fun z => ENNReal.ofReal (D z))

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]

private theorem unitary_scaling {z : ℂ} (hz : ‖z‖ = 1) :
    MeasurePreserving (fun x : E => z • x) ρ ρ := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  let e := LinearEquiv.smulOfNeZero ℂ E z hz0
  have he : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  have hmap := Measure.isAddLeftInvariant_eq_smul (ρ.map e) ρ
  have hpre : e ⁻¹' ball (0 : E) 1 = ball 0 1 := by
    ext x
    change z • x ∈ ball (0 : E) 1 ↔ _
    simp [mem_ball, norm_smul, hz]
  have hc := congrArg (fun μ : Measure E => μ (ball 0 1)) hmap
  rw [Measure.map_apply he measurableSet_ball, hpre, Measure.smul_apply, ENNReal.smul_def,
    smul_eq_mul] at hc
  have hi := (ENNReal.mul_left_inj (measure_ball_pos ρ (0 : E) zero_lt_one).ne'
    measure_ball_ne_top).mp (hc.symm.trans (one_mul _).symm)
  have h1 := ENNReal.coe_eq_one.mp hi
  rw [h1, one_smul] at hmap
  exact ⟨he, hmap⟩

private theorem affine_volume (x : E) (c : ℂ) (hc : c ≠ 0) :
    ρ.map (fun w => x + c • w) =
      ENNReal.ofReal (‖c‖ ^ Module.finrank ℝ E)⁻¹ • ρ := by
  have hn := norm_pos_iff.mpr hc
  let a := c / (‖c‖ : ℂ)
  have ha : ‖a‖ = 1 := by
    unfold a
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hn, div_self hn.ne']
  let R := fun w : E => ‖c‖ • w
  let T := fun w => x + w
  let S := fun w : E => a • w
  have he : (fun w : E => x + c • w) = T ∘ R ∘ S := by
    funext w
    have h : (‖c‖ : ℂ) * a = c := by
      unfold a
      rw [mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn.ne')]
    change x + c • w = x + (‖c‖ : ℂ) • a • w
    rw [← mul_smul, h]
  have hT : MeasurePreserving T ρ ρ := measurePreserving_add_left ρ x
  have hS : MeasurePreserving S ρ ρ := unitary_scaling ρ ha
  have hR : Measurable R := by unfold R; fun_prop
  rw [he, ← Measure.map_map hT.measurable (hR.comp hS.measurable),
    ← Measure.map_map hR hS.measurable, hS.map_eq]
  unfold R
  rw [Measure.map_addHaar_smul ρ hn.ne', abs_of_pos (by positivity),
    Measure.map_smul _ hT.measurable.aemeasurable, hT.map_eq]

/-- First move the density into the new coordinate using the
inverse affine map. Then rescale the base measure. -/
theorem native_affine_law : nativeAffineLawContract := by
  intro E _ _ _ _ _ ρ _ η x c hη hc π D
  let A := fun w : E => x + c • w
  let B := fun z : E => c⁻¹ • (z - x)
  let F := fun z => ENNReal.ofReal (η (B z))
  let r := (‖c‖ ^ Module.finrank ℝ E)⁻¹
  have hA : Measurable A := by unfold A; fun_prop
  have hb (w : E) : B (A w) = w := by simp [A, B, inv_smul_smul₀ hc]
  have hF : Measurable F := by unfold F B; fun_prop
  have hm : π.map A = (ρ.map A).withDensity F := by
    ext s hs
    rw [Measure.map_apply hA hs, withDensity_apply _ hs, setLIntegral_map hs hF hA]
    unfold π
    rw [withDensity_apply _ (hA hs)]
    simp only [F, hb]
  have hD : (fun z => ENNReal.ofReal (D z)) = ENNReal.ofReal r • F := by
    funext z
    exact ENNReal.ofReal_mul (by positivity)
  rw [hD, withDensity_smul _ hF, ← withDensity_smul_measure]
  exact hm.trans (by rw [show ρ.map A = ENNReal.ofReal r • ρ from affine_volume ρ x c hc])

end DifferentialGeometry.PDE.RicciFlow
end
