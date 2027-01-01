/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Rectifiable.LocalGoodPieces
import RicciFlow.MeasureTheory.Measure.NormalizedHausdorff

/-! The fixed-tolerance assembly criterion in Euclidean-volume normalization.
The dimensional normalization factor is retained in the smallness threshold. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Cancel the positive finite dimensional Hausdorff normalization exactly. -/
theorem normalizedHausdorffMeasure_le_normalization_mul_iff (k : ℕ) (S : Set X)
    (B : ℝ≥0∞) :
    normalizedHausdorffMeasure k X S ≤ (hausdorffVolumeNormalization k : ℝ≥0∞) * B ↔
      μH[(k : ℝ)] S ≤ B := by
  change (hausdorffVolumeNormalization k : ℝ≥0∞) * μH[(k : ℝ)] S ≤
      (hausdorffVolumeNormalization k : ℝ≥0∞) * B ↔ _
  exact ENNReal.mul_le_mul_iff_right
    (ENNReal.coe_ne_zero.mpr (hausdorffVolumeNormalization_pos k).ne') ENNReal.coe_ne_top

/-- Finiteness is unchanged by the normalization, for arbitrary sets. -/
theorem normalizedHausdorffMeasure_ne_top_iff (k : ℕ) (S : Set X) :
    normalizedHausdorffMeasure k X S ≠ ⊤ ↔ μH[(k : ℝ)] S ≠ ⊤ := by
  change (hausdorffVolumeNormalization k : ℝ≥0∞) * μH[(k : ℝ)] S ≠ ⊤ ↔ _
  simp [ENNReal.mul_eq_top, (hausdorffVolumeNormalization_pos k).ne']

end MeasureTheory

namespace Metric
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Local good pieces measured in the paper's normalization imply rectifiability
at one fixed tolerance smaller than the dimensional normalization factor. -/
theorem countablyRectifiable_of_local_good_pieces_normalized (k : ℕ)
    {S : Set X} (hS : MeasurableSet S) (hfin : normalizedHausdorffMeasure k X S ≠ ⊤)
    (C : ℝ≥0) (hC : 0 < C) (hCa : C < hausdorffVolumeNormalization k)
    {R : ℝ} (hR : 0 < R)
    (hlocal : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r ≤ R →
      ∃ A : Set X, A ⊆ S ∧ MeasurableSet A ∧ CountablyRectifiable k A ∧
        normalizedHausdorffMeasure k X ((S ∩ ball x r) \ A) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal r ^ k) :
    CountablyRectifiable k S := by
  let a := hausdorffVolumeNormalization k
  have ha : 0 < a := hausdorffVolumeNormalization_pos k
  apply countablyRectifiable_of_local_good_pieces k hS
    ((normalizedHausdorffMeasure_ne_top_iff k S).mp hfin)
    (C / a) (div_pos hC ha) ((div_lt_one ha).mpr hCa) hR
  intro x hx r hr hrR
  obtain ⟨A, hAS, hAm, hAr, hAb⟩ := hlocal x hx r hr hrR
  refine ⟨A, hAS, hAm, hAr, ?_⟩
  apply (normalizedHausdorffMeasure_le_normalization_mul_iff k _ _).mp
  change normalizedHausdorffMeasure k X _ ≤
    (a : ℝ≥0∞) * (((C / a : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ k)
  rw [← mul_assoc, ENNReal.coe_div ha.ne', ENNReal.mul_div_cancel
    (ENNReal.coe_ne_zero.mpr ha.ne') ENNReal.coe_ne_top]
  exact hAb

end Metric
