/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.HaarTranslationProduct
import CheegerColdingNaber.MeasureTheory.EuclideanTranslationInvariance
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-! The original vector-translation invariant measure has the canonical Euclidean volume factor. -/
noncomputable section
namespace MeasureTheory.Measure
open Set Metric
open scoped ENNReal

/-- Coordinate translation invariance determines the original full Euclidean
product measure, using its actual unit-ball strip to normalize the transverse measure. -/
theorem eq_euclidean_volume_prod_of_coordinate_translation_invariant
    {ι Y : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace Y] [ProperSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure (EuclideanSpace ℝ ι × Y)) [IsFiniteMeasureOnCompacts μ]
    (haxis : ∀ j : ι, ∀ t : ℝ,
      μ.map (fun x => (PiLp.single 2 j t + x.1, x.2)) = μ) :
    ∃ η : Measure Y, IsFiniteMeasureOnCompacts η ∧ μ = volume.prod η := by
  let B : Set (EuclideanSpace ℝ ι) := closedBall 0 1
  have hB : MeasurableSet B := measurableSet_closedBall
  have hBc : IsCompact (closure B) := by
    rw [IsClosed.closure_eq isClosed_closedBall]
    exact isCompact_closedBall _ _
  have hB0 : volume B ≠ 0 := (measure_closedBall_pos volume 0 (by norm_num : (0:ℝ) < 1)).ne'
  have hBt : volume B ≠ ⊤ := (isCompact_closedBall (0 : EuclideanSpace ℝ ι) 1).measure_lt_top.ne
  let η₀ : Measure Y := (μ.restrict (B ×ˢ univ)).map Prod.snd
  let η : Measure Y := (volume B)⁻¹ • η₀
  have hη₀ {S : Set Y} (hS : MeasurableSet S) : η₀ S = μ (B ×ˢ S) := by
    rw [show η₀ = (μ.restrict (B ×ˢ univ)).map Prod.snd from rfl,
      Measure.map_apply measurable_snd hS, Measure.restrict_apply (measurable_snd hS)]
    congr 1
    ext x
    simp [and_comm]
  let : IsFiniteMeasureOnCompacts η₀ := ⟨fun K hK => by
    rw [hη₀ hK.measurableSet]
    exact ((isCompact_closedBall (0 : EuclideanSpace ℝ ι) 1).prod hK).measure_lt_top⟩
  have hη : IsFiniteMeasureOnCompacts η :=
    IsFiniteMeasureOnCompacts.smul η₀ (ENNReal.inv_ne_top.mpr hB0)
  exact ⟨η, hη, eq_haar_prod_of_translation_invariant volume μ
    (map_vector_translation_eq_of_coordinate_translations μ haxis) hB hBc hB0 hBt⟩
end MeasureTheory.Measure
