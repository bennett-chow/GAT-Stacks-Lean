/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! # The exact spatial Jacobian in the fixed-pole radial shadow argument -/

noncomputable section
open Set MeasureTheory AffineMap
namespace RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Exact ordinary spatial Haar measure, with no comparison to a kernel law.
The parameter `t` is the affine segment parameter. -/
theorem segment_slice_preimage_measure (μ : Measure E) [μ.IsAddHaarMeasure]
    (p : E) {t : ℝ} (ht : t ≠ 0) (S : Set E) :
    μ ((fun x => lineMap p x t) ⁻¹' S) =
      ENNReal.ofReal |(t ^ Module.finrank ℝ E)⁻¹| * μ S := by
  have same : (fun x => lineMap p x t) ⁻¹' S =
      (fun x : E => t • x) ⁻¹' ((fun y => (1 - t) • p + y) ⁻¹' S) := by
    ext x
    simp only [mem_preimage, lineMap_apply_module]
  rw [same, Measure.addHaar_preimage_smul μ ht, measure_preimage_add]

end RicciFlow.VolumeDichotomy.Closing
