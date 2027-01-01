/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-! # Lebesgue measure under affine preimages
For `a ≠ 0`, the preimage of a real set under `t ↦ a t + b` has `|a⁻¹|` times its Lebesgue
measure, and null-measurable sets have null-measurable preimages.
-/
open MeasureTheory Set

namespace Real

/-- Lebesgue measure of the preimage of a set under an affine map `t ↦ a t + b`, `a ≠ 0`. -/
theorem volume_preimage_affine {a : ℝ} (ha : a ≠ 0) (b : ℝ) (S : Set ℝ) :
    volume ((fun t => a * t + b) ⁻¹' S) = ENNReal.ofReal |a⁻¹| * volume S := by
  change volume ((a * ·) ⁻¹' ((· + b) ⁻¹' S)) = _
  rw [Real.volume_preimage_mul_left ha, measure_preimage_add_right]

/-- Preimages of null-measurable sets under affine maps `t ↦ a t + b`, `a ≠ 0`, are
null-measurable. -/
theorem nullMeasurableSet_preimage_affine {a : ℝ} (ha : a ≠ 0) (b : ℝ) {S : Set ℝ}
    (hS : NullMeasurableSet S volume) :
    NullMeasurableSet ((fun t => a * t + b) ⁻¹' S) volume := by
  have hf : Measurable (fun t : ℝ => a * t + b) := (measurable_const_mul a).add_const b
  refine hS.preimage ⟨hf, Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_⟩
  rw [Measure.map_apply hf hA, volume_preimage_affine ha, h0, mul_zero]

end Real
