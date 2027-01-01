/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentSpatialCoverSlicing
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The time grid on a fixed negative slab and its spatial covering exponent -/
noncomputable section
open Set Filter
open scoped NNReal Topology
namespace RicciFlow.VolumeDichotomy

/-- The radius associated with `m²` separated times on the unit interval. -/
def tangentCoverGridRadius (m : ℕ) : ℝ≥0 := 1 / (2 * m)

/-- The actual grid times lie between -2 and -1, independently of the radius. -/
def tangentCoverGridTime (m : ℕ) (i : Fin (m ^ 2)) : Iio (0 : ℝ) :=
  ⟨-2 + (i.val : ℝ) / (m : ℝ) ^ 2, by
    have hi : (i.val : ℝ) < (m : ℝ) ^ 2 := by exact_mod_cast i.isLt
    have hm : (0 : ℝ) < (m : ℝ) ^ 2 := lt_of_le_of_lt (Nat.cast_nonneg _) hi
    change -2 + (i.val : ℝ) / (m : ℝ) ^ 2 < 0
    linarith only [(div_lt_one hm).mpr hi]⟩

theorem tangentCoverGridTime_mem (m : ℕ) (i : Fin (m ^ 2)) :
    (tangentCoverGridTime m i : ℝ) ∈ Icc (-2) (-1) := by
  have hi : (i.val : ℝ) < (m : ℝ) ^ 2 := by exact_mod_cast i.isLt
  have hm : (0 : ℝ) < (m : ℝ) ^ 2 := lt_of_le_of_lt (Nat.cast_nonneg _) hi
  change -2 ≤ -2 + _ ∧ -2 + _ ≤ -1
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hm.le)
  · linarith only [(div_lt_one hm).mpr hi]

/-- A star ball at this radius can meet at most one grid time. -/
theorem tangentCoverGridTime_separated {m : ℕ} (hm : 0 < m) {i j : Fin (m ^ 2)} (hij : i < j) :
    (tangentCoverGridTime m i : ℝ) + 2 * (tangentCoverGridRadius m : ℝ) ^ 2 <
      tangentCoverGridTime m j := by
  have pos : (0 : ℝ) < m := by exact_mod_cast hm
  have step : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_iff.mpr hij)
  change -2 + (i.val : ℝ) / (m : ℝ) ^ 2 + 2 * (1 / (2 * (m : ℝ))) ^ 2 <
    -2 + (j.val : ℝ) / (m : ℝ) ^ 2
  field_simp
  nlinarith only [step, pos, sq_pos_of_pos pos]

/-- The parabolic covering exponent loses exactly two when averaged over these times. -/
theorem tangentCoverGrid_count {m : ℕ} (hm : 0 < m) (K d : ℝ) :
    K * (tangentCoverGridRadius m : ℝ) ^ (-(d + 2)) / (m ^ 2 : ℕ) =
      4 * K * (tangentCoverGridRadius m : ℝ) ^ (-d) := by
  let r : ℝ := tangentCoverGridRadius m
  have p : (0 : ℝ) < m := by exact_mod_cast hm
  have hr : 0 < r := by change 0 < 1 / (2 * (m : ℝ)); positivity
  have inv : r ^ (- (2 : ℝ)) = 4 * (m : ℝ) ^ 2 := by
    rw [Real.rpow_neg hr.le, Real.rpow_two]
    change ((1 / (2 * (m : ℝ))) ^ 2)⁻¹ = _
    field_simp
    ring
  change K * r ^ (-(d + 2)) / _ = 4 * K * r ^ (-d)
  rw [neg_add, Real.rpow_add hr, inv, Nat.cast_pow]
  field_simp

end RicciFlow.VolumeDichotomy
