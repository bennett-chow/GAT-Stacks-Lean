/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Positive-value distributions and observables vanishing at zero -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace RicciFlow.Analysis

/-- Finite real measures are determined by their strict upper tails, including
atoms at any level. -/
theorem measure_eq_of_Ioi (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s, μ (Ioi s) = ν (Ioi s)) : μ = ν := by
  apply μ.ext_of_Ioc ν
  intro a b hab
  rw [← Ioi_sdiff_Ioi, measure_sdiff (Ioi_subset_Ioi hab.le) nullMeasurableSet_Ioi
    (measure_ne_top μ _), measure_sdiff (Ioi_subset_Ioi hab.le) nullMeasurableSet_Ioi
    (measure_ne_top ν _), h a, h b]

/-- Actual positive-value pushforward, retaining all positive plateau atoms. -/
def positiveDistribution {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u : X → ℝ) : Measure ℝ :=
  (μ.restrict {x | 0 < u x}).map u

/-- A strict upper tail of the positive-value distribution is the source
superlevel at the maximum of zero and the threshold. -/
theorem positiveDistribution_Ioi {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {u : X → ℝ} (hu : Measurable u) (s : ℝ) :
    positiveDistribution μ u (Ioi s) = μ {x | max 0 s < u x} := by
  rw [positiveDistribution, Measure.map_apply hu measurableSet_Ioi,
    Measure.restrict_apply (hu measurableSet_Ioi)]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_ofPred_eq, max_lt_iff]
  exact and_comm

/-- Finite positive superlevel measure gives a finite positive-value
pushforward, without requiring finite ambient volume. -/
theorem isFiniteMeasure_positiveDistribution {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {u : X → ℝ} (hu : Measurable u)
    (hfin : μ {x | 0 < u x} < ∞) : IsFiniteMeasure (positiveDistribution μ u) := by
  constructor
  simpa only [positiveDistribution, Measure.map_apply hu MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ] using hfin

/-- Equality of nonnegative strict superlevels gives equality of the entire
positive-value distributions, with no atom-free assumption. -/
theorem positiveDistribution_eq_of_superlevels {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    {u : X → ℝ} {v : Y → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hfin : μ {x | 0 < u x} < ∞)
    (h : ∀ s, 0 ≤ s → μ {x | s < u x} = ν {y | s < v y}) :
    positiveDistribution μ u = positiveDistribution ν v := by
  let : IsFiniteMeasure (positiveDistribution μ u) :=
    isFiniteMeasure_positiveDistribution μ hu hfin
  let : IsFiniteMeasure (positiveDistribution ν v) :=
    isFiniteMeasure_positiveDistribution ν hv (by rw [← h 0 le_rfl]; exact hfin)
  apply measure_eq_of_Ioi
  intro s
  rw [positiveDistribution_Ioi μ hu, positiveDistribution_Ioi ν hv]
  exact h _ (le_max_left _ _)

/-- Any measurable observable vanishing at zero integrates over the actual
positive-value distribution of a nonnegative input. -/
theorem integral_positiveDistribution {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {u : X → ℝ} (hu : Measurable u) (hnonneg : ∀ x, 0 ≤ u x)
    {F : ℝ → ℝ} (hF : Measurable F) (hzero : F 0 = 0) :
    ∫ s, F s ∂positiveDistribution μ u = ∫ x, F (u x) ∂μ := by
  rw [positiveDistribution, integral_map hu.aemeasurable hF.aestronglyMeasurable]
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [] with x hx
  have hux : u x = 0 := le_antisymm (le_of_not_gt hx) (hnonneg x)
  rw [hux, hzero]

/-- Integrability also transports through the positive-value distribution;
thus the integral identity need not rely on totalized nonintegrable integrals. -/
theorem integrable_positiveDistribution_iff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {u : X → ℝ} (hu : Measurable u) (hnonneg : ∀ x, 0 ≤ u x)
    {F : ℝ → ℝ} (hF : Measurable F) (hzero : F 0 = 0) :
    Integrable F (positiveDistribution μ u) ↔ Integrable (fun x => F (u x)) μ := by
  rw [positiveDistribution, integrable_map_measure hF.aestronglyMeasurable hu.aemeasurable]
  apply integrableOn_iff_integrable_of_support_subset
  intro x hx
  change 0 < u x
  by_contra h
  have hux : u x = 0 := le_antisymm (le_of_not_gt h) (hnonneg x)
  exact hx (by simp only [Function.comp_apply, hux, hzero])

/-- Equal positive-value distributions preserve every measurable observable
vanishing at zero. This includes the zero input and positive plateaux. -/
theorem integral_eq_of_positiveDistribution_eq {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    {u : X → ℝ} {v : Y → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hupos : ∀ x, 0 ≤ u x) (hvpos : ∀ y, 0 ≤ v y)
    (heq : positiveDistribution μ u = positiveDistribution ν v)
    {F : ℝ → ℝ} (hF : Measurable F) (hzero : F 0 = 0) :
    ∫ x, F (u x) ∂μ = ∫ y, F (v y) ∂ν := by
  rw [← integral_positiveDistribution μ hu hupos hF hzero,
    ← integral_positiveDistribution ν hv hvpos hF hzero, heq]

end RicciFlow.Analysis
