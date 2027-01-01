/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.CartesianVolume

/-! # Native Schwarzschild volume as a density on a Euclidean product -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal Manifold

namespace DifferentialGeometry.Schwarzschild

private local instance : MeasurableSpace chartDomain := borel _
private local instance : BorelSpace chartDomain := ⟨rfl⟩

def productCoord (z : chartDomain) : E2 × E3 := WithLp.ofLp z.val

theorem continuous_productCoord : Continuous productCoord :=
  (WithLp.prod_continuous_ofLp 2 E2 E3).comp continuous_subtype_val

def productRadius (m : ℝ) (x : E2) := m + ‖x‖^2 / (4*m)

def productDensity (m : ℝ) (z : E2 × E3) : ℝ := (productRadius m z.1)^2 / ‖z.2‖^3

theorem measurable_productRadius (m : ℝ) : Measurable (productRadius m) := by
  unfold productRadius; fun_prop

theorem measurable_productDensity (m : ℝ) : Measurable (productDensity m) :=
  (((measurable_productRadius m).comp measurable_fst).pow_const 2).div
    (measurable_snd.norm.pow_const 3)

theorem cartRadius_productRadius (m : ℝ) (z : chartDomain) :
    cartRadius m z.val = productRadius m (productCoord z).1 := cartRadius_eq m z.val

theorem volumeFactor_toLp (m : ℝ) (z : E2 × E3) :
    volumeFactor m (WithLp.toLp 2 z) = productDensity m z := by
  unfold volumeFactor productDensity productRadius
  rw [cartRadius_eq]; rfl

theorem lintegral_productCoord {m : ℝ} (hm : 0 < m)
    {F : E2 × E3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F (productCoord z) ∂metricVolume hm) =
      ∫⁻ z : E2 × E3, ENNReal.ofReal (productDensity m z) * F z := by
  let G (z : Model) := F (WithLp.ofLp z)
  have hG : Measurable G := hF.comp (WithLp.prod_continuous_ofLp 2 E2 E3).measurable
  change (∫⁻ z, G z.val ∂metricVolume hm) = _
  rw [← lintegral_map hG continuous_subtype_val.measurable,metricVolume_map hm,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_volumeFactor m).ennreal_ofReal hG]
  have hsup : Function.support (fun z : Model => ENNReal.ofReal (volumeFactor m z) * G z) ⊆
      (chartDomain : Set Model) := by
    intro z hz
    change 0 < polarSq z
    rw [polarSq_eq]
    by_contra! hh
    have hy : polarL z = 0 := by simpa using hh
    exact hz (by simp [volumeFactor,hy])
  simp only [Pi.mul_apply]
  rw [setLIntegral_eq_of_support_subset hsup]
  have hmp := WithLp.volume_preserving_toLp E2 E3
  rw [← hmp.map_eq,lintegral_map (f := fun z => ENNReal.ofReal (volumeFactor m z) * G z)
    ((measurable_volumeFactor m).ennreal_ofReal.mul hG) hmp.measurable]
  exact lintegral_congr (fun z =>
    congrArg (fun y => ENNReal.ofReal y * F z) (volumeFactor_toLp m z))

theorem setLIntegral_productCoord {m : ℝ} (hm : 0 < m)
    {s : Set (E2 × E3)} (hs : MeasurableSet s) {F : E2 × E3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z in productCoord ⁻¹' s, F (productCoord z) ∂metricVolume hm) =
      ∫⁻ z in s, ENNReal.ofReal (productDensity m z) * F z := by
  rw [← lintegral_indicator (continuous_productCoord.measurable hs),← lintegral_indicator hs]
  change (∫⁻ z, s.indicator F (productCoord z) ∂metricVolume hm) = _
  rw [lintegral_productCoord hm (hF.indicator hs)]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ s <;> simp [hz]

end DifferentialGeometry.Schwarzschild
