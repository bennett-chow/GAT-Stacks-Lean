/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-! # A segment hitting a deleted set spends quantitative parameter time in its tube -/

noncomputable section
open Set Metric MeasureTheory AffineMap
namespace RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The variable measured here is an affine segment parameter, not physical
Ricci-flow time. A hit after parameter `2η` forces a full preceding parameter
interval of length `r/(L+1)` to lie inside the spatial `r`-tube. -/
theorem segment_hit_tube_occupation_lower_bound
    (p q : E) {S : Set E} {L r η t : ℝ}
    (hL : 0 ≤ L) (length : dist p q ≤ L) (hr : 0 < r)
    (step : r / (L + 1) ≤ η) (ht : t ∈ Icc (2 * η) 1)
    (hit : lineMap p q t ∈ S) :
    ENNReal.ofReal (r / (L + 1)) ≤
      volume {s : ℝ | s ∈ Icc η 1 ∧ lineMap p q s ∈ thickening r S} := by
  let h := r / (L + 1)
  have hp : 0 < h := div_pos hr (by linarith)
  have hmul : h * (L + 1) = r := div_mul_cancel₀ _ (by linarith)
  have hsmall : h * L < r := by nlinarith
  have included : Icc (t - h) t ⊆
      {s : ℝ | s ∈ Icc η 1 ∧ lineMap p q s ∈ thickening r S} := by
    intro s hs
    refine ⟨⟨?_, hs.2.trans ht.2⟩, ?_⟩
    · change h ≤ η at step
      linarith [ht.1, hs.1]
    · apply mem_thickening_iff.mpr
      refine ⟨lineMap p q t, hit, ?_⟩
      rw [dist_lineMap_lineMap, Real.dist_eq]
      have habs : |s - t| ≤ h := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact (mul_le_mul habs length (dist_nonneg : 0 ≤ dist p q) hp.le).trans_lt hsmall
  calc
    ENNReal.ofReal (r / (L + 1)) = volume (Icc (t - h) t) := by
      rw [Real.volume_Icc]
      congr 1
      dsimp [h]
      ring
    _ ≤ volume {s : ℝ | s ∈ Icc η 1 ∧ lineMap p q s ∈ thickening r S} :=
      measure_mono included

end RicciFlow.VolumeDichotomy.Closing
