/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Restrict

/-! Atomic decomposition on a countable range and upper bounds from singleton
masses. The exact decomposition needs injectivity; the upper bound permits
repeated locations and therefore may overcount. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure
variable {X ι : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable ι]

/-- Restriction to a countable injective range is the actual weighted Dirac sum. -/
theorem restrict_range_eq_sum_smul_dirac (μ : Measure X) (f : ι → X)
    (hf : Function.Injective f) :
    μ.restrict (range f) = Measure.sum (fun i => μ {f i} • Measure.dirac (f i)) := by
  have heq : range f = ⋃ i, ({f i} : Set X) := by ext x; simp
  rw [heq, Measure.restrict_iUnion]
  · simp only [Measure.restrict_singleton]
  · intro i j hij
    exact disjoint_singleton.mpr (fun h => hij (hf h))
  · intro i
    exact measurableSet_singleton _

omit [MeasurableSingletonClass X] in
/-- Singleton mass bounds control the measure on a countable range. -/
theorem restrict_range_le_sum_smul_dirac (μ : Measure X) (f : ι → X)
    (w : ι → ℝ≥0∞) (hbound : ∀ i, μ {f i} ≤ w i) :
    μ.restrict (range f) ≤ Measure.sum (fun i => w i • Measure.dirac (f i)) := by
  have heq : range f = ⋃ i, ({f i} : Set X) := by ext x; simp
  rw [heq]
  apply Measure.restrict_iUnion_le.trans
  apply Measure.le_iff.mpr
  intro S hS
  simp only [Measure.sum_apply _ hS, Measure.restrict_singleton, Measure.smul_apply, smul_eq_mul]
  apply ENNReal.tsum_le_tsum
  intro i
  gcongr
  exact hbound i

end MeasureTheory.Measure
