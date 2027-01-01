/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.FlatTrace

/-! # Changing the time in a lossless trace comparison

This is an implication about comparison data. The function used to
bound the quotient is rescaled along with its contact cost. There is
no assertion that the rescaled function is another log Laplacian.
-/

namespace Real

/-- With no old-form error the reference cancels. Use the zero scalar
function as reference in the target inequality, so its coefficients are
irrelevant. The differential bound and pole cost acquire the same factor. -/
theorem FlatTraceComparison.change_time {X : Type*} {S : X → ℝ} {k h A c : ℝ}
    (data : FlatTraceComparison k A 0 c S) (hk : 0 < k) (hh : 0 < h) (ε d : ℝ) :
    FlatTraceComparison h A ε d S := by
  obtain ⟨pos, Q, T, L, ψ, B, neg, old, _, lap, contact⟩ := data
  have hp := div_pos hk hh
  refine ⟨pos, Q, fun _ => 0, fun y => k / h * L y, ψ, k / h * B, neg, ?_, ?_, ?_, ?_⟩
  · intro x
    simpa using old x
  · intro x
    simpa using (pos x).le
  · intro x
    calc
      _ = k / h * ((Q x / S x - 1) / k) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (lap x) hp.le
  · intro δ hd
    obtain ⟨y, bound, maximum⟩ := contact δ hd
    refine ⟨y, ?_, maximum⟩
    rw [mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left bound hp.le

end Real
