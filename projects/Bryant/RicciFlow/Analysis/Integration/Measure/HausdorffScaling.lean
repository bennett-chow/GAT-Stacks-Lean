/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# Normalized Hausdorff measure under an exact dilation

An exact positive distance multiplier gives the expected d-dimensional measure
factor. Extended nonnegative values retain infinite area, and dimension zero is
included. No smoothness or rectifiability theorem is needed for this scaling law.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace RicciFlow.Analysis.Integration.Measure
variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- Euclidean-normalized Hausdorff measure scales by the d-th power of an exact
positive distance multiplier, for every set including sets of infinite measure. -/
theorem euclideanHausdorffMeasure_image_of_edist_mul {f : X → Y} {c : ℝ≥0}
    (hc : 0 < c) (hf : ∀ x y, edist (f x) (f y) = (c : ℝ≥0∞) * edist x y)
    (d : ℕ) (S : Set X) :
    MeasureTheory.Measure.euclideanHausdorffMeasure d (f '' S) =
      (c : ℝ≥0∞) ^ d * MeasureTheory.Measure.euclideanHausdorffMeasure d S := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc.ne'
  have hctop : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hLip : LipschitzWith c f := fun x y => (hf x y).le
  have hAnti : AntilipschitzWith c⁻¹ f := by
    intro x y
    rw [hf, ENNReal.coe_inv hc.ne', ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
  have hHaus : (MeasureTheory.Measure.hausdorffMeasure (d : ℝ)) (f '' S) =
      (c : ℝ≥0∞) ^ d * (MeasureTheory.Measure.hausdorffMeasure (d : ℝ)) S := by
    apply le_antisymm
    · simpa only [ENNReal.rpow_natCast] using hLip.hausdorffMeasure_image_le
        (show (0 : ℝ) ≤ d by positivity) S
    · have ha := hAnti.le_hausdorffMeasure_image (show (0 : ℝ) ≤ d by positivity) S
      simp only [ENNReal.rpow_natCast] at ha
      calc
        (c : ℝ≥0∞) ^ d * (MeasureTheory.Measure.hausdorffMeasure (d : ℝ)) S ≤
            (c : ℝ≥0∞) ^ d * ((c⁻¹ : ℝ≥0) ^ d *
              (MeasureTheory.Measure.hausdorffMeasure (d : ℝ)) (f '' S)) :=
          mul_le_mul_right ha _
        _ = (MeasureTheory.Measure.hausdorffMeasure (d : ℝ)) (f '' S) := by
          rw [← mul_assoc, ENNReal.coe_inv hc.ne', ← mul_pow,
            ENNReal.mul_inv_cancel hc0 hctop, one_pow, one_mul]
  simp only [MeasureTheory.Measure.euclideanHausdorffMeasure_def,
    MeasureTheory.Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, hHaus]
  ac_rfl

end RicciFlow.Analysis.Integration.Measure
