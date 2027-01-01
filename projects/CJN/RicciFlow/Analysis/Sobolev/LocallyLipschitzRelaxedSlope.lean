/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.LocallyLipschitzCheegerEnergy
import RicciFlow.Analysis.Sobolev.LocallyLipschitzSlopeL2
import RicciFlow.Analysis.Sobolev.RelaxedSlopeEnergyMeasure
import RicciFlow.Analysis.Sobolev.RelaxedSlopeOrder
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Actual relaxed slopes of locally Lipschitz functions

A nonnegative L2 majorant of the actual asymptotic slope is an actual relaxed
slope. Compare restricted energies on all open sets, then compare their finite
energy measures and recover pointwise domination. The original measure need
not be finite or locally finite; no global Lipschitz bound is required.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

theorem isRelaxedSlope_of_locallyLipschitz {μ : Measure X} {f : X → ℝ}
    (hf : LocallyLipschitz f) (hmem : MemLp f 2 μ) (G : Lp ℝ 2 μ)
    (hG : ∀ᵐ x ∂μ, (asymptoticLipschitz f x).toReal ≤ G x) :
    IsRelaxedSlope μ (hmem.toLp f) G := by
  have hG0 : 0 ≤ G := (Lp.coeFn_nonneg G).mp (hG.mono fun x hx =>
    ENNReal.toReal_nonneg.trans hx)
  have hG' : ∀ᵐ x ∂μ, asymptoticLipschitz f x ≤ ENNReal.ofReal (G x) := by
    filter_upwards [hG] with x hx
    rw [← ENNReal.ofReal_toReal (asymptoticLipschitz_ne_top_of_locallyLipschitz hf x)]
    exact ENNReal.ofReal_le_ofReal hx
  let ν := μ.withDensity (fun x => ENNReal.ofReal (G x ^ 2))
  have hν (s : Set X) (hs : MeasurableSet s) :
      ν s = ENNReal.ofReal (∫ x in s, G x ^ 2 ∂μ) := by
    rw [withDensity_apply _ hs]
    exact (ofReal_integral_eq_lintegral_ofReal ((Lp.memLp G).integrable_sq.restrict)
      (Eventually.of_forall fun x => sq_nonneg _)).symm
  let : IsFiniteMeasure ν := ⟨by rw [hν univ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  have hpre (s : Set X) (hs : MeasurableSet s) :
      lipschitzPreEnergy (μ.restrict s) f ≤ (2 : ℝ≥0∞)⁻¹ * ν s := by
    rw [lipschitzPreEnergy, withDensity_apply _ hs]
    apply mul_le_mul' le_rfl
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hG', ae_restrict_of_ae ((Lp.coeFn_nonneg G).mpr hG0)]
      with x hx h0
    rw [ENNReal.ofReal_pow h0]
    exact pow_le_pow_left' hx 2
  have hfinite : cheegerEnergy μ (hmem.toLp f) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (cheegerEnergy_le_lipschitzPreEnergy_of_locallyLipschitz hf hmem)
    apply ne_top_of_le_ne_top _ (by simpa using hpre univ MeasurableSet.univ)
    exact ENNReal.mul_ne_top (by norm_num) (measure_ne_top ν univ)
  let u := hmem.toLp f
  let ρ := relaxedSlopeEnergyMeasure u hfinite
  have hopen (s : Set X) (hs : IsOpen s) : ρ s ≤ ν s := by
    rw [show ρ s = 2 * cheegerEnergy (μ.restrict s) (Lp.restrictL2 μ s u) from
      relaxedSlopeEnergyMeasure_open u hfinite hs]
    have hc := cheegerEnergy_le_lipschitzPreEnergy_of_locallyLipschitz hf (hmem.restrict s)
    rw [show u = hmem.toLp f from rfl, Lp.restrictL2_toLp]
    calc
      2 * cheegerEnergy (μ.restrict s) ((hmem.restrict s).toLp f) ≤
          2 * ((2 : ℝ≥0∞)⁻¹ * ν s) := mul_le_mul' le_rfl (hc.trans (hpre s hs.measurableSet))
      _ = ν s := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hmeas : ρ ≤ ν := by
    intro s
    rw [s.measure_eq_iInf_isOpen ν]
    apply le_iInf
    intro U
    apply le_iInf
    intro hsU
    apply le_iInf
    intro hU
    exact (measure_mono hsU).trans (hopen U hU)
  have hsquares : (fun x => minimalRelaxedSlope u hfinite x ^ 2) ≤ᵐ[μ]
      (fun x => G x ^ 2) := by
    apply ae_le_of_forall_setIntegral_le (Lp.memLp _).integrable_sq (Lp.memLp G).integrable_sq
    intro s hs _
    have hh := hmeas s
    rw [show ρ s = ENNReal.ofReal (∫ x in s, minimalRelaxedSlope u hfinite x ^ 2 ∂μ) from
      relaxedSlopeEnergyMeasure_apply u hfinite hs, hν s hs] at hh
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => sq_nonneg _)).mp hh
  apply (minimalRelaxedSlope_spec u hfinite).1.mono
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [hsquares, (Lp.coeFn_nonneg _).mpr (minimalRelaxedSlope_spec u hfinite).1.nonneg,
    (Lp.coeFn_nonneg G).mpr hG0] with x hx h0 h1
  exact (sq_le_sq₀ h0 h1).mp hx

end MeasureTheory
