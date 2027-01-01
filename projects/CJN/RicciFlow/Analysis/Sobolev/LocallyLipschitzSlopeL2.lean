/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.AsymptoticSlopeL2
import RicciFlow.Topology.MetricSpace.LocallyLipschitzSlope

/-!
# The asymptotic slope of a locally Lipschitz function

Local Lipschitzness makes the actual neighborhood slope finite at every point.
Its L2 membership is equivalent to finite raw energy, and its half-squared
L2 norm equals that raw energy. No global Lipschitz bound is required.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem memLp_asymptoticLipschitz_toReal_iff_of_locallyLipschitz {μ : Measure X} {f : X → ℝ}
    (hf : LocallyLipschitz f) :
    MemLp (fun x => (asymptoticLipschitz f x).toReal) 2 μ ↔ lipschitzPreEnergy μ f ≠ ∞ := by
  have hm : Measurable (fun x => (asymptoticLipschitz f x).toReal) :=
    (measurable_asymptoticLipschitz f).ennreal_toReal
  have he : (fun x => ENNReal.ofReal ((asymptoticLipschitz f x).toReal ^ 2)) =
      fun x => asymptoticLipschitz f x ^ 2 := by
    funext x
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (asymptoticLipschitz_ne_top_of_locallyLipschitz hf x)]
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,
    ← lintegral_ofReal_ne_top_iff_integrable (hm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall (fun _ => sq_nonneg _)), he]
  unfold lipschitzPreEnergy
  simp [ENNReal.mul_eq_top]

omit [OpensMeasurableSpace X] in
theorem lipschitzPreEnergy_eq_half_norm_slope_sq_of_locallyLipschitz {μ : Measure X} {f : X → ℝ}
    (hlocal : LocallyLipschitz f)
    (hf : MemLp (fun x => (asymptoticLipschitz f x).toReal) 2 μ) :
    lipschitzPreEnergy μ f =
      (2 : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (‖hf.toLp (fun x => (asymptoticLipschitz f x).toReal)‖ ^ 2) := by
  rw [lipschitzPreEnergy, ← hf.lintegral_nnnorm_sq_eq_norm_toLp_sq]
  congr 1
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (asymptoticLipschitz_ne_top_of_locallyLipschitz hlocal x)]

end MeasureTheory
