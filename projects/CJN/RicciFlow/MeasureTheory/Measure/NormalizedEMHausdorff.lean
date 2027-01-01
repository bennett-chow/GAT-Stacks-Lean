/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors

Adapted from DifferentialGeometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
See project notes for exact provenance.
-/
import RicciFlow.MeasureTheory.Measure.NormalizedHausdorff

/-! The same Euclidean normalization on extended metric spaces.
This adapter leaves the existing metric-space definition unchanged. -/

noncomputable section
open Set Metric
open scoped NNReal ENNReal
namespace MeasureTheory

/-- Extended-metric form of the project's existing normalized Hausdorff measure. -/
def normalizedHausdorffEMeasure (n : ℕ) {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] : Measure X :=
  hausdorffVolumeNormalization n • μH[(n : ℝ)]

/-- On metric spaces this is exactly the existing normalization, not merely
a proportional or null-set-equivalent measure. -/
theorem normalizedHausdorffEMeasure_eq_normalizedHausdorffMeasure (n : ℕ) (X : Type*)
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    normalizedHausdorffEMeasure n = normalizedHausdorffMeasure n X := rfl

@[simp] theorem normalizedHausdorffEMeasure_euclidean (n : ℕ) :
    (normalizedHausdorffEMeasure n : Measure (EuclideanSpace ℝ (Fin n))) = volume :=
  normalizedHausdorffMeasure_euclidean n

/-- Lipschitz image control with the same finite dimensional normalization. -/
theorem normalizedHausdorffEMeasure_image_le
    {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} {s : Set X} (hf : LipschitzOnWith K f s) (n : ℕ) :
    normalizedHausdorffEMeasure n (f '' s) ≤
      (K : ℝ≥0∞) ^ n * normalizedHausdorffEMeasure n s := by
  have h := hf.hausdorffMeasure_image_le (show (0 : ℝ) ≤ n by positivity)
  simp only [ENNReal.rpow_natCast] at h
  simp only [normalizedHausdorffEMeasure, Measure.smul_apply]
  exact (mul_le_mul_right h _).trans_eq (mul_left_comm _ _ _)

end MeasureTheory
