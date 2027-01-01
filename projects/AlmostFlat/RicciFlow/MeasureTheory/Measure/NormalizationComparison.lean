/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Normalization preserves mutual measure comparison

Both the density and the total mass may change. Their comparison constants
multiply when the two finite nonzero measures are normalized separately.
-/

open Set
open scoped ENNReal
namespace MeasureTheory.Measure
variable {M : Type*} [MeasurableSpace M]

/-- Mutual comparison controls the actual separately normalized measures.
The constants may be extended nonnegative reals. -/
theorem normalized_le_of_mutual_le (μ ν : Measure M)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ univ ≠ 0) (hν : ν univ ≠ 0) {a b : ℝ≥0∞}
    (hμν : μ ≤ a • ν) (hνμ : ν ≤ b • μ) :
    (μ univ)⁻¹ • μ ≤ (a * b) • ((ν univ)⁻¹ • ν) := by
  apply Measure.le_iff.mpr
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul]
  apply (ENNReal.mul_le_mul_iff_right hν (measure_ne_top ν univ)).mp
  have hmass := Measure.le_iff.mp hνμ univ MeasurableSet.univ
  have hset := Measure.le_iff.mp hμν s hs
  simp only [Measure.smul_apply, smul_eq_mul] at hmass hset
  calc
    _ ≤ (b * μ univ) * ((μ univ)⁻¹ * μ s) := by gcongr
    _ = b * μ s := by
      rw [mul_assoc b, ← mul_assoc (μ univ),
        ENNReal.mul_inv_cancel hμ (measure_ne_top μ univ), one_mul]
    _ ≤ b * (a * ν s) := by gcongr
    _ = ν univ * (a * b * ((ν univ)⁻¹ * ν s)) := by
      rw [show ν univ * (a * b * ((ν univ)⁻¹ * ν s)) =
        a * b * ((ν univ * (ν univ)⁻¹) * ν s) by ring,
        ENNReal.mul_inv_cancel hν (measure_ne_top ν univ), one_mul]
      ring

end MeasureTheory.Measure
