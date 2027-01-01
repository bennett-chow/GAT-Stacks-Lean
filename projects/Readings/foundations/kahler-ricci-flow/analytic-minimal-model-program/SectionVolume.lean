/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.KltSmoothing
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Volumes from squared section norms on the resolution -/

open Filter Set
open scoped Topology

namespace MeasureTheory

variable {Z ι : Type*} [TopologicalSpace Z] [Fintype ι]
  {u : Z → ℝ} {ρ : ι → Z → ℝ} {a : ι → ℝ}

/-- A positive background coefficient, squared norms and discrepancies.
Zero discrepancies allow padding the list with trivial sections. -/
structure HasDivisorWeights (u : Z → ℝ) (ρ : ι → Z → ℝ) (a : ι → ℝ) : Prop where
  continuous : Continuous u
  positive : ∀ x, 0 < u x
  sections : ∀ i, Continuous (ρ i)
  nonnegative : ∀ i x, 0 ≤ ρ i x
  discrepancy : ∀ i, -1 < a i

/-- Add the same small quantity to each squared norm. At zero use
only the almost everywhere values of the density. -/
noncomputable def sectionVolume (u : Z → ℝ) (ρ : ι → Z → ℝ) (a : ι → ℝ)
    (t : ℝ) (x : Z) : ℝ := u x * ∏ i, (ρ i x + t) ^ a i

/-- The smoothing is positive even on the exceptional divisor. -/
theorem HasDivisorWeights.smooth_positive (data : HasDivisorWeights u ρ a) {t : ℝ} (ht : 0 < t)
    (x : Z) : 0 < sectionVolume u ρ a t x :=
  mul_pos (data.positive _) (Finset.prod_pos fun i _ =>
    Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (data.nonnegative i _) ht) _)

/-- Continuity at a positive smoothing parameter requires no lower
bound on a section norm. -/
theorem HasDivisorWeights.continuous_volume (data : HasDivisorWeights u ρ a)
    {t : ℝ} (ht : 0 < t) : Continuous (sectionVolume u ρ a t) :=
  data.continuous.mul (continuous_finsetProd _ fun i _ =>
    ((data.sections i).add continuous_const).rpow_const fun x =>
      Or.inl (add_pos_of_nonneg_of_pos (data.nonnegative i x) ht).ne')

variable [MeasurableSpace Z] [OpensMeasurableSpace Z]

/-- Measurability includes the singular limit. -/
theorem HasDivisorWeights.measurable_volume (data : HasDivisorWeights u ρ a)
    (t : ℝ) : Measurable (sectionVolume u ρ a t) :=
  data.continuous.measurable.mul (Finset.measurable_prod _ fun i _ =>
    (((data.sections i).measurable.add measurable_const).pow_const (a i)))

/-- A positive regularization has full support and finite mass. -/
theorem HasDivisorWeights.measure [CompactSpace Z] (data : HasDivisorWeights u ρ a)
    (V : Measure Z) [IsFiniteMeasure V] [V.IsOpenPosMeasure] {t : ℝ} (ht : 0 < t) :
    let μ := V.withDensity (fun x => ENNReal.ofReal (sectionVolume u ρ a t x))
    IsFiniteMeasure μ ∧ μ.IsOpenPosMeasure := by
  have hf : Integrable (sectionVolume u ρ a t) V :=
    (data.continuous_volume ht).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ac := withDensity_absolutelyContinuous' (μ := V)
    (data.measurable_volume t).ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun x => ENNReal.ofReal_ne_zero_iff.mpr (data.smooth_positive ht x))
  refine ⟨isFiniteMeasure_withDensity_ofReal hf.hasFiniteIntegral, ⟨?_⟩⟩
  exact fun _ ho ne h => (ho.measure_pos V ne).ne' (ac h)

end MeasureTheory
