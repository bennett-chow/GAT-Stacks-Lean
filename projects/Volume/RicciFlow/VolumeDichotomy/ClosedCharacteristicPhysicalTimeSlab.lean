/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Group.Measure

/-! # Changing from elapsed characteristic time to the original physical time -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace RicciFlow.VolumeDichotomy

/-- The whole closed elapsed-time slab has exactly the original physical time
integral, even for a slice-volume packing function with no measurability premise. -/
theorem characteristic_integral_on_physical_time_slab (a b : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ s in Icc (a - b) 0, f (b + s)) = ∫⁻ t in Icc a b, f t := by
  have pre : (b + ·) ⁻¹' Icc a b = Icc (a - b) 0 := by
    ext s
    change (a ≤ b + s ∧ b + s ≤ b) ↔ a - b ≤ s ∧ s ≤ 0
    constructor <;> rintro ⟨lo,hi⟩ <;> constructor <;> linarith
  rw [← pre]
  exact (measurePreserving_add_left volume b).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addLeft b) f _

end RicciFlow.VolumeDichotomy
