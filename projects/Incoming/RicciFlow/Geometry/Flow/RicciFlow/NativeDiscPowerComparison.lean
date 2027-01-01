/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAffineCoordinates

/-! # Metric estimates in powers of the exceptional product -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Express the two metric bounds using the original product
of squared divisor norms. The comparison constant and exponent
are independent of all local tests. -/
def nativeDiscPowerComparisonContract : Prop :=
  ∀ {ι : Type*} [Fintype ι] (r : ι → ℝ) (N : ℕ) (H G : ℝ),
    0 < ∏ i, r i →
    let L := 1 - Real.log (∏ i, r i)
    (Real.exp (-(N : ℝ) * L) * H ≤ G ∧ G ≤ Real.exp ((N : ℝ) * L) * H) ↔
      (Real.exp (-(N : ℝ)) * (∏ i, r i) ^ N * H ≤ G ∧
        Real.exp (-(N : ℝ)) * (∏ i, r i) ^ N * G ≤ H)

/-- The same positive weight works on both sides. Multiplying
through avoids division by either metric on the zero vector. -/
theorem native_disc_power_comparison : nativeDiscPowerComparisonContract := by
  intro ι _ r N H G hr L
  have he : Real.exp (-(N : ℝ) * L) = Real.exp (-(N : ℝ)) * (∏ i, r i) ^ N := by
    rw [show -(N : ℝ) * L = -N + (N : ℝ) * Real.log (∏ i, r i) by unfold L; ring,
      Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hr N)]
  rw [← he, neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _),
    inv_mul_le_iff₀ (Real.exp_pos _)]

end DifferentialGeometry.PDE.RicciFlow
end
