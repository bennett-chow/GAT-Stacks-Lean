/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.OuterBlock

/-! # Original-ball unnormalized error is at most a fixed multiple of mass squared -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Schwarzschild

private local instance : MeasurableSpace chartDomain := borel _
private local instance : BorelSpace chartDomain := ⟨rfl⟩

def errorIntegralConstant : ℝ≥0∞ := ENNReal.ofReal polarWeight *
  (8 * radialKernelIntegral + 40 * volume outerX) * volume outerY

theorem errorIntegralConstant_ne_top : errorIntegralConstant ≠ ⊤ := by
  have hx : volume outerX ≠ ⊤ := measure_ball_lt_top.ne
  have hy := volume_outerY_ne_top
  have hk := radialKernelIntegral_ne_top
  unfold errorIntegralConstant
  finiteness

private theorem outer_integral_fst {f : E2 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w in outerBox, f w.1) = (∫⁻ x in outerX, f x) * volume outerY := by
  change (∫⁻ w in outerX ×ˢ outerY, f w.1 ∂(volume.prod volume)) = _
  rw [setLIntegral_prod (fun w : E2 × E3 => f w.1) (hf.comp measurable_fst).aemeasurable]
  simp only [lintegral_const,Measure.restrict_apply_univ]
  rw [lintegral_mul_const _ hf]

private def weight (m : ℝ) (x : E2) : ℝ≥0∞ :=
  ENNReal.ofReal (m^2/(productRadius m x)^2)

private theorem measurable_weight (m : ℝ) : Measurable (weight m) :=
  (measurable_const.div ((measurable_productRadius m).pow_const 2)).ennreal_ofReal

private def integratedMajor (m : ℝ) (x : E2) : ℝ≥0∞ :=
  ENNReal.ofReal polarWeight * (2 * weight m x + 40 * ENNReal.ofReal (m^2))

private theorem measurable_integratedMajor (m : ℝ) : Measurable (integratedMajor m) :=
  measurable_const.mul ((measurable_const.mul (measurable_weight m)).add measurable_const)

private theorem density_major_le {m : ℝ} (hm : 0 < m) {w : E2 × E3} (hw : w ∈ outerBox) :
    ENNReal.ofReal (productDensity m w) * ENNReal.ofReal (errorMajor m (productRadius m w.1)) ≤
      integratedMajor m w.1 := by
  have hd : 0 ≤ productDensity m w := by unfold productDensity; positivity
  rw [← ENNReal.ofReal_mul hd]
  apply (ENNReal.ofReal_le_ofReal (density_times_major hm hw)).trans_eq
  unfold integratedMajor weight
  rw [ENNReal.ofReal_mul polarWeight_pos.le,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 40)]
  norm_num

private theorem integratedMajor_bound {m : ℝ} (hm : 0 < m) :
    (∫⁻ w in outerBox, integratedMajor m w.1) ≤ ENNReal.ofReal (m^2) * errorIntegralConstant := by
  rw [outer_integral_fst (measurable_integratedMajor m)]
  have hw : (∫⁻ x in outerX, weight m x) ≤ ENNReal.ofReal ((2*m)^2)*radialKernelIntegral :=
    (setLIntegral_le_lintegral outerX (weight m)).trans_eq (lintegral_radial_weight hm)
  have hm' : ENNReal.ofReal ((2*m)^2) = 4*ENNReal.ofReal (m^2) := by
    rw [mul_pow,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2^2)]
    norm_num
  unfold integratedMajor
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left (f := fun a => 2 * weight m a) (measurable_const.mul (measurable_weight m)),
    lintegral_const_mul _ (measurable_weight m),lintegral_const,Measure.restrict_apply_univ]
  rw [hm'] at hw
  apply le_trans (mul_le_mul_left (mul_le_mul_right
    (add_le_add_left (mul_le_mul_right hw 2) _) (ENNReal.ofReal polarWeight)) _) _
  unfold errorIntegralConstant
  apply le_of_eq
  ring

theorem error_integral_le {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1 / 4) (e : Direction)
    {F : chartDomain → ℝ} (hF : ∀ z ∈ splitBall hm e,
      F z ≤ errorMajor m (productRadius m (productCoord z).1)) :
    (∫⁻ z in splitBall hm e, ENNReal.ofReal (F z) ∂metricVolume hm) ≤
      ENNReal.ofReal (m^2) * errorIntegralConstant := by
  let H (w : E2 × E3) := ENNReal.ofReal (errorMajor m (productRadius m w.1))
  have hH : Measurable H := (measurable_errorMajor m).ennreal_ofReal
  calc
    _ ≤ ∫⁻ z in splitBall hm e, H (productCoord z) ∂metricVolume hm :=
      setLIntegral_mono' (measurableSet_splitBall hm e)
        (fun z hz => ENNReal.ofReal_le_ofReal (hF z hz))
    _ ≤ ∫⁻ z in productCoord ⁻¹' outerBox, H (productCoord z) ∂metricVolume hm :=
      lintegral_mono_set (splitBall_subset_outerBox hm hm₁ e)
    _ = _ := setLIntegral_productCoord hm measurableSet_outerBox hH
    _ ≤ ∫⁻ w in outerBox, integratedMajor m w.1 :=
      setLIntegral_mono' measurableSet_outerBox (fun _ hw => density_major_le hm hw)
    _ ≤ _ := integratedMajor_bound hm

end DifferentialGeometry.Schwarzschild
