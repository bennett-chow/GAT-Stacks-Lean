/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ScalarClosedDiagonalSource

/-! # The scalar time window lies in the original canonical comparison slab -/
noncomputable section
open Set
namespace RicciFlow.VolumeDichotomy

/-- The same depth used to construct the positive-pole closed row also covers
its original canonical times. This discharges the time-window premise in the
actual rescaled metric-jet convergence theorem. -/
theorem scalar_old_window_subset_classicalSlab {n k : ℕ} {q h : ℝ}
    (hq : 0 < q) (hh : h ≤ q / 2) (hd : scalarSourceDepth n q ≤ k) :
    Icc (-1 + 2 * ((-((n : ℝ) + 1)) / q)) (-1 + 2 * (h / q)) ⊆
      (classicalSlab (2 * k + 1)).carrier := by
  have hcast : (scalarSourceDepth n q : ℝ) ≤ (k : ℝ) := by exact_mod_cast hd
  have hdepth : ((n : ℝ) + 1) / q ≤ (k : ℝ) := (Nat.le_ceil _).trans hcast
  have hhi : h / q ≤ 1 / 2 := (div_le_iff₀ hq).mpr (by linarith)
  intro t ht
  change -(((2 * k + 1 : ℕ) : ℝ) + 1) ≤ t ∧ t ≤ 0
  rw [neg_div] at ht
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> linarith [ht.1, ht.2]

end RicciFlow.VolumeDichotomy
