/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.SpecificLimits.Basic

/-! Buffered dyadic radii for exhausting the entire exterior of a compact set. -/
namespace DifferentialGeometry.FourManifold

theorem exists_outward_buffered_core {s : ℕ → ℝ} (hs : ∀ i, 0 < s i)
    (hd : ∀ i, s (i + 1) = 2 * s i) {r : ℝ} (hr : s 0 ≤ r) :
    ∃ i, r / s i ∈ Set.Icc (7 / 10) (7 / 5) := by
  have hpow (i : ℕ) : s i = (2:ℝ)^i * s 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [hd,ih,pow_succ]; ring
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (r / s 0) (by norm_num : (1:ℝ)<2)
  have hex : ∃ i, r ≤ 7/5*s i := ⟨i,by
    have hu := (div_lt_iff₀ (hs 0)).mp hi
    rw [← hpow i] at hu
    linarith [hs i]⟩
  classical
  let k := Nat.find hex
  refine ⟨k,(le_div_iff₀ (hs _)).mpr ?_,(div_le_iff₀ (hs _)).mpr (Nat.find_spec hex)⟩
  cases he : k with
  | zero => linarith [hs 0]
  | succ j =>
    have hj : ¬r ≤ 7/5*s j := Nat.find_min hex (show j < k by omega)
    rw [hd]
    linarith [lt_of_not_ge hj]

end DifferentialGeometry.FourManifold
