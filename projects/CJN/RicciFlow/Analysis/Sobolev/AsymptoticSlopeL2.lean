/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.CheegerEnergy
import RicciFlow.MeasureTheory.Function.BoundedL2Multiplier

/-!
# The actual asymptotic slope as an L2 function

For globally Lipschitz functions the neighborhood slope is finite everywhere.
Finite preenergy is equivalent to L2 membership of its real-valued slope, and
the half-squared norm is exactly the preenergy. Actual almost-everywhere slope
majorants give the corresponding energy bound, without a finite-mass assumption.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace Metric
variable {X : Type*} [PseudoMetricSpace X]

theorem asymptoticLipschitz_ne_top {f : X → ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K f) (x : X) : asymptoticLipschitz f x ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (asymptoticLipschitz_le hK x)
end Metric

namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem memLp_asymptoticLipschitz_toReal_iff {μ : Measure X} {f : X → ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K f) :
    MemLp (fun x => (asymptoticLipschitz f x).toReal) 2 μ ↔ lipschitzPreEnergy μ f ≠ ∞ := by
  have hm : Measurable (fun x => (asymptoticLipschitz f x).toReal) :=
    (measurable_asymptoticLipschitz f).ennreal_toReal
  have he : (fun x => ENNReal.ofReal ((asymptoticLipschitz f x).toReal ^ 2)) =
      fun x => asymptoticLipschitz f x ^ 2 := by
    funext x
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (asymptoticLipschitz_ne_top hK x)]
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,
    ← lintegral_ofReal_ne_top_iff_integrable (hm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall (fun _ => sq_nonneg _)), he]
  unfold lipschitzPreEnergy
  simp [ENNReal.mul_eq_top]

omit [OpensMeasurableSpace X] in
theorem lipschitzPreEnergy_eq_half_norm_slope_toLp_sq {μ : Measure X} {f : X → ℝ}
    {K : ℝ≥0} (hK : LipschitzWith K f)
    (hf : MemLp (fun x => (asymptoticLipschitz f x).toReal) 2 μ) :
    lipschitzPreEnergy μ f =
      (2 : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (‖hf.toLp (fun x => (asymptoticLipschitz f x).toReal)‖ ^ 2) := by
  rw [lipschitzPreEnergy, ← hf.lintegral_nnnorm_sq_eq_norm_toLp_sq]
  congr 1
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (asymptoticLipschitz_ne_top hK x)]

omit [OpensMeasurableSpace X] in
theorem lipschitzPreEnergy_le_half_norm_sq_of_slope_le {μ : Measure X} {f : X → ℝ}
    {K : ℝ≥0} (hK : LipschitzWith K f) (G : Lp ℝ 2 μ)
    (hG : ∀ᵐ x ∂μ, (asymptoticLipschitz f x).toReal ≤ G x) :
    lipschitzPreEnergy μ f ≤ (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖G‖ ^ 2) := by
  have hg := (Lp.memLp G).lintegral_nnnorm_sq_eq_norm_toLp_sq
  rw [Lp.toLp_coeFn] at hg
  rw [lipschitzPreEnergy, ← hg]
  gcongr 1
  apply lintegral_mono_ae
  filter_upwards [hG] with x hx
  apply pow_le_pow_left' _ 2
  rw [← ENNReal.ofReal_toReal (asymptoticLipschitz_ne_top hK x),
    ← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
  exact ENNReal.ofReal_le_ofReal (hx.trans (le_abs_self _))
end MeasureTheory
