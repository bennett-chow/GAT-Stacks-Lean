/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.Collapse

/-! # Cubic unnormalized squared Gram error on the original quarter-radius ball -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Schwarzschild

private local instance : MeasurableSpace chartDomain := borel _
private local instance : BorelSpace chartDomain := ⟨rfl⟩

def gramIntegralConstant := ENNReal.ofReal (9*polarWeight) * (volume outerX * volume outerY)

theorem gramIntegralConstant_ne_top : gramIntegralConstant ≠ ⊤ := by
  have hx : volume outerX ≠ ⊤ := measure_ball_lt_top.ne
  have hy := volume_outerY_ne_top
  unfold gramIntegralConstant
  finiteness

theorem gram_integral_le {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1 / 4) (e : Direction) (a b : Fin 3) :
    (∫⁻ z in splitBall hm e,
      ENNReal.ofReal ((originalGram hm e a b z - (if a=b then 1 else 0))^2) ∂metricVolume hm) ≤
      ENNReal.ofReal (m^3) * gramIntegralConstant := by
  let H (w : E2 × E3) := ENNReal.ofReal (9*m^2/(productRadius m w.1)^2)
  have hH : Measurable H := (measurable_const.div
    (((measurable_productRadius m).comp measurable_fst).pow_const 2)).ennreal_ofReal
  have hD (w : E2 × E3) (hw : w ∈ shrinkingCylinder m) :
      ENNReal.ofReal (productDensity m w) * H w ≤ ENNReal.ofReal ((9*polarWeight)*m^2) := by
    have hr : 0 < productRadius m w.1 := by unfold productRadius; positivity
    have hY : 1/‖w.2‖^3 ≤ polarWeight :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le hw.2.1 3)
    unfold H productDensity
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = 9*m^2*(1/‖w.2‖^3) := by field_simp
      _ ≤ 9*m^2*polarWeight := mul_le_mul_of_nonneg_left hY (by positivity)
      _ = _ := by ring
  have hsub := (riemannianBallOf_mono (metric m hm) (boltLine e 0)
    (by norm_num : (1/4 : ℝ) ≤ 1)).trans (unitBall_subset_shrinkingCylinder hm e)
  calc
    _ ≤ ∫⁻ z in splitBall hm e, H (productCoord z) ∂metricVolume hm := by
      apply setLIntegral_mono' (measurableSet_splitBall hm e)
      intro z hz
      exact ENNReal.ofReal_le_ofReal ((small_ball_squared_gram_error hm hm₁ e a b hz).trans_eq
        (by rw [cartRadius_productRadius]))
    _ ≤ ∫⁻ z in productCoord ⁻¹' shrinkingCylinder m, H (productCoord z) ∂metricVolume hm :=
      lintegral_mono_set hsub
    _ = _ := setLIntegral_productCoord hm (measurableSet_shrinkingCylinder m) hH
    _ ≤ ∫⁻ _w in shrinkingCylinder m, ENNReal.ofReal ((9*polarWeight)*m^2) :=
      setLIntegral_mono' (measurableSet_shrinkingCylinder m) hD
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply_univ,volume_shrinkingCylinder hm,
        ENNReal.ofReal_mul (mul_nonneg (by norm_num) polarWeight_pos.le),
        ENNReal.ofReal_pow hm.le,ENNReal.ofReal_pow hm.le]
      unfold gramIntegralConstant
      ring

end DifferentialGeometry.Schwarzschild
