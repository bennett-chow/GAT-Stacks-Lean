/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Radii avoiding atoms of the distance distribution. -/
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace MeasureTheory

/-- Every nonempty interval of radii contains a sphere of zero measure for
an s-finite Borel measure. This is stronger than a null ball frontier in a
general metric space. -/
theorem exists_null_sphere_radius
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [SFinite μ] (x : X) {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Ioo a b, μ (sphere x r) = 0 := by
  have hc : Set.Countable {r : ℝ | 0 < μ (sphere x r)} := by
    exact Measure.countable_meas_level_set_pos (continuous_id.dist continuous_const).measurable
  have hzero := hc.measure_zero volume
  have hm := measure_sdiff_null (s := Ioo a b) hzero
  have hpos : 0 < volume (Ioo a b \ {r : ℝ | 0 < μ (sphere x r)}) := by
    rw [hm, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  obtain ⟨r, hr, hnr⟩ := nonempty_of_measure_ne_zero hpos.ne'
  exact ⟨r, hr, le_antisymm (not_lt.mp hnr) bot_le⟩
end MeasureTheory
