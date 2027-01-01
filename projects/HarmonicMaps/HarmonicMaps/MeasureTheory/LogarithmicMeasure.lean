/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Interval masses for the logarithmic measure

The actual density is the nonnegative inverse radius with respect to real
Lebesgue measure. No separate measure alias is introduced.
-/

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace MeasureTheory

/-- A positive logarithmic interval has its exact log-ratio mass. -/
theorem volume_withDensity_inv_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) (Ioc a b) =
      ENNReal.ofReal (Real.log (b / a)) := by
  have hc : ContinuousOn (fun r : ℝ => r⁻¹) (Icc a b) :=
    continuousOn_inv₀.mono fun r hr => ne_of_gt (ha.trans_le hr.1)
  have hi : IntegrableOn (fun r : ℝ => r⁻¹) (Ioc a b) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc a b)] (fun r : ℝ => r⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact inv_nonneg.mpr (ha.le.trans hr.1.le)
  rw [withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]


/-- Adding the lower endpoint does not change logarithmic interval mass. -/
theorem volume_withDensity_inv_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) (Icc a b) =
      ENNReal.ofReal (Real.log (b / a)) := by
  rw [← measure_congr Ioc_ae_eq_Icc]
  exact volume_withDensity_inv_Ioc ha hab

end MeasureTheory
