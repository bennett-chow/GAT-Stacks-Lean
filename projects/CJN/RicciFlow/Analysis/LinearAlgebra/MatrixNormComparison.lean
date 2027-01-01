/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.GramBounds

/-! Explicit comparison of entrywise matrix bounds and the infinity operator norm. -/

noncomputable section
open Finset
open scoped Matrix.Norms.Operator NNReal
namespace Matrix

/-- The infinity operator norm controls every matrix entry with constant one. -/
theorem abs_apply_le_linfty_opNorm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (i j : Fin k) : |A i j| ≤ ‖A‖ := by
  calc
    _ = ‖A i j‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑ b, ‖A i b‖ := single_le_sum (fun b _ => norm_nonneg _) (mem_univ j)
    _ ≤ _ := sum_norm_row_le_linfty_opNorm A i

/-- Entrywise bounds imply an infinity operator bound with explicit rank loss.
This makes the source's entrywise matrix convention comparable with our norm. -/
theorem linfty_opNorm_le_card_mul_of_apply_le {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hA : ∀ i j, |A i j| ≤ b) : ‖A‖ ≤ (k : ℝ) * b := by
  rw [Matrix.linfty_opNorm_def]
  have hsum (i : Fin k) : (∑ j, ‖A i j‖₊ : ℝ≥0) ≤ ⟨(k : ℝ) * b, by positivity⟩ := by
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_sum, coe_nnnorm, Real.norm_eq_abs]
    calc
      (∑ j, |A i j|) ≤ ∑ _j : Fin k, b := sum_le_sum fun j _ => hA i j
      _ = _ := by simp; rfl
  exact_mod_cast (Finset.sup_le (fun i _ => hsum i))

end Matrix
