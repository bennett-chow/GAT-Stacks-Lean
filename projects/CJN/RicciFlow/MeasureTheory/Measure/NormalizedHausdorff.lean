/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! Hausdorff measure normalized to equal ordinary Euclidean volume. The scalar
is defined by Haar uniqueness, so no unproved numerical normalization formula
is assumed. It is strictly positive and finite in every finite dimension. -/

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory

/-- The positive finite dimensional normalization taking diameter-power
Hausdorff measure to Euclidean volume. -/
def hausdorffVolumeNormalization (n : ℕ) : ℝ≥0 :=
  Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n)))
    μH[Module.finrank ℝ (EuclideanSpace ℝ (Fin n))]

theorem hausdorffVolumeNormalization_pos (n : ℕ) :
    0 < hausdorffVolumeNormalization n :=
  Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

/-- Riemannian normalization of n-dimensional Hausdorff measure on an arbitrary
metric space. Equality with smooth Riemannian volume on manifolds is a separate
geometric theorem; Euclidean equality is proved below. -/
def normalizedHausdorffMeasure (n : ℕ) (X : Type*) [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] : Measure X :=
  hausdorffVolumeNormalization n • μH[(n : ℝ)]

@[simp] theorem normalizedHausdorffMeasure_euclidean (n : ℕ) :
    normalizedHausdorffMeasure n (EuclideanSpace ℝ (Fin n)) = volume := by
  simpa [normalizedHausdorffMeasure, hausdorffVolumeNormalization] using
    (Measure.isAddLeftInvariant_eq_smul
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
      μH[Module.finrank ℝ (EuclideanSpace ℝ (Fin n))]).symm

@[simp] theorem normalizedHausdorffMeasure_apply_eq_zero_iff (n : ℕ) {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (s : Set X) :
    normalizedHausdorffMeasure n X s = 0 ↔ μH[(n : ℝ)] s = 0 := by
  simp [normalizedHausdorffMeasure, Measure.smul_apply,
    (hausdorffVolumeNormalization_pos n).ne']

theorem normalizedHausdorffMeasure_absolutelyContinuous (n : ℕ) (X : Type*)
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    normalizedHausdorffMeasure n X ≪ μH[(n : ℝ)] := by
  intro s hs
  exact (normalizedHausdorffMeasure_apply_eq_zero_iff n s).mpr hs

theorem hausdorffMeasure_absolutelyContinuous_normalized (n : ℕ) (X : Type*)
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    μH[(n : ℝ)] ≪ normalizedHausdorffMeasure n X := by
  intro s hs
  exact (normalizedHausdorffMeasure_apply_eq_zero_iff n s).mp hs

end MeasureTheory
