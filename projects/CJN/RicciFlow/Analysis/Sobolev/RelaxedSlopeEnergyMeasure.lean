/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeOpenRestriction
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The canonical relaxed-slope energy measure

The actual squared canonical slope defines a finite measure absolutely
continuous with respect to the original measure. Its total mass is twice
Cheeger energy. On proper metric Borel spaces, its value on an open set is
twice the restricted energy, and restriction commutes with this construction.
No quadraticity or finite total original measure is assumed.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The finite measure with density the squared canonical relaxed slope.
Its total mass is twice Cheeger energy. -/
def relaxedSlopeEnergyMeasure {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) : Measure X :=
  μ.withDensity (fun x => ENNReal.ofReal (minimalRelaxedSlope u hu x ^ 2))

theorem relaxedSlopeEnergyMeasure_apply {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) {s : Set X} (hs : MeasurableSet s) :
    relaxedSlopeEnergyMeasure u hu s =
      ENNReal.ofReal (∫ x in s, minimalRelaxedSlope u hu x ^ 2 ∂μ) := by
  rw [relaxedSlopeEnergyMeasure, withDensity_apply _ hs]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp (minimalRelaxedSlope u hu)).integrable_sq.restrict)
    (Eventually.of_forall (fun x => sq_nonneg _))).symm

instance relaxedSlopeEnergyMeasure_finite {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) : IsFiniteMeasure (relaxedSlopeEnergyMeasure u hu) := by
  constructor
  rw [relaxedSlopeEnergyMeasure_apply u hu MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top

theorem relaxedSlopeEnergyMeasure_absolutelyContinuous {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) : relaxedSlopeEnergyMeasure u hu ≪ μ :=
  withDensity_absolutelyContinuous _ _

theorem relaxedSlopeEnergyMeasure_univ {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) :
    relaxedSlopeEnergyMeasure u hu univ = 2 * cheegerEnergy μ u := by
  rw [relaxedSlopeEnergyMeasure_apply u hu MeasurableSet.univ, Measure.restrict_univ,
    (minimalRelaxedSlope_spec u hu).2]
  have hnorm : (∫ x, minimalRelaxedSlope u hu x ^ 2 ∂μ) =
      ‖minimalRelaxedSlope u hu‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
  rw [hnorm, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

end MeasureTheory
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

theorem relaxedSlopeEnergyMeasure_open {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) {s : Set X} (hs : IsOpen s) :
    relaxedSlopeEnergyMeasure u hu s =
      2 * cheegerEnergy (μ.restrict s) (Lp.restrictL2 μ s u) := by
  rw [relaxedSlopeEnergyMeasure_apply u hu hs.measurableSet,
    cheegerEnergy_open_restrict_eq u hu hs, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

theorem relaxedSlopeEnergyMeasure_restrict_open {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) {s : Set X} (hs : IsOpen s) :
    relaxedSlopeEnergyMeasure (Lp.restrictL2 μ s u) (cheegerEnergy_restrict_ne_top u hu s) =
      (relaxedSlopeEnergyMeasure u hu).restrict s := by
  unfold relaxedSlopeEnergyMeasure
  rw [minimalRelaxedSlope_open_restrict u hu hs,
    restrict_withDensity hs.measurableSet]
  apply withDensity_congr_ae
  filter_upwards [Lp.coeFn_restrictL2 μ s (minimalRelaxedSlope u hu)] with x hx
  rw [hx]

end MeasureTheory
