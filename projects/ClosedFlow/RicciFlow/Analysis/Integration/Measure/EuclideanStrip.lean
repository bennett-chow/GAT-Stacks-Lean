/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Exact one-sided Euclidean strip volumes -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace RicciFlow.Analysis.Integration.Measure

/-- Split the first Euclidean coordinate from the remaining Euclidean coordinates. -/
def euclideanHeadTailL2 {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ℝ × EuclideanSpace ℝ (Fin n) :=
  (x 0, WithLp.toLp 2 (fun i => x i.succ))

/-- The actual coordinate split preserves Euclidean volume, with standard
one-dimensional length times the remaining Euclidean volume on the target. -/
theorem measurePreserving_euclideanHeadTailL2 {n : ℕ} :
    MeasurePreserving (euclideanHeadTailL2 (n := n)) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (n + 1))
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin n))
  convert h3.comp (h2.comp h1) using 1
  funext x
  rfl

/-- A one-sided strip over a measurable Euclidean base has exactly height
times base volume, including infinite base volume. -/
theorem volume_euclidean_strip {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : MeasurableSet B) (h : ℝ) :
    volume (euclideanHeadTailL2 ⁻¹' (Icc 0 h ×ˢ B)) = ENNReal.ofReal h * volume B := by
  rw [measurePreserving_euclideanHeadTailL2.measure_preimage
    (measurableSet_Icc.prod hB).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero]

/-- The normalized one-sided strip over a shrinking closed thickening of a
compact base tends to that base's volume. -/
theorem tendsto_normalized_euclidean_strip {n : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsCompact B) :
    Tendsto (fun ε : ℝ =>
      volume (euclideanHeadTailL2 ⁻¹' (Icc 0 ε ×ˢ Metric.cthickening ε B)) /
        ENNReal.ofReal ε) (𝓝[>] (0 : ℝ)) (𝓝 (volume B)) := by
  apply Tendsto.congr' _
    ((tendsto_measure_cthickening_of_isCompact (μ := volume) hB).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [volume_euclidean_strip Metric.isClosed_cthickening.measurableSet,
    mul_comm, ENNReal.mul_div_cancel_right (ENNReal.ofReal_ne_zero_iff.mpr hε)
      ENNReal.ofReal_ne_top]

end RicciFlow.Analysis.Integration.Measure
