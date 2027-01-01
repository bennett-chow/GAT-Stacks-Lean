/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.DeterminantDifference
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Integral determinant oscillation from the original entry oscillations. -/
noncomputable section
open MeasureTheory Finset Filter
universe u
namespace Matrix
/-- A constant depending only on size and an entry bound controls integral
oscillation of a determinant from the identity on any measure space. -/
theorem exists_nonneg_integral_det_sub_one_le_entries (n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X)
      (A : X → Matrix (Fin n) (Fin n) ℝ),
      (∀ᵐ x ∂μ, ∀ a b, |A x a b| ≤ R) →
      Integrable (fun x => |(A x).det - 1|) μ →
      (∀ a b, Integrable (fun x => |A x a b - if a = b then 1 else 0|) μ) →
      (∫ x, |(A x).det - 1| ∂μ) ≤
        C * ∑ a, ∑ b, ∫ x, |A x a b - if a = b then 1 else 0| ∂μ := by
  obtain ⟨C, hC, hdet⟩ := exists_nonneg_det_sub_le_sum_entries n (le_trans (by norm_num) hR)
  refine ⟨C, hC, fun {X} _ μ A hA hAi hEi => ?_⟩
  have hI (a b : Fin n) : |(1 : Matrix (Fin n) (Fin n) ℝ) a b| ≤ R := by
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab] <;> linarith
  have hpt : ∀ᵐ x ∂μ, |(A x).det - 1| ≤
      C * ∑ a, ∑ b, |A x a b - if a = b then 1 else 0| := by
    filter_upwards [hA] with x hx
    simpa only [Matrix.det_one, Matrix.one_apply] using hdet (A x) 1 hx hI
  have hsum : Integrable (fun x => ∑ a, ∑ b, |A x a b - if a = b then 1 else 0|) μ :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hEi a b
  calc
    _ ≤ ∫ x, C * ∑ a, ∑ b, |A x a b - if a = b then 1 else 0| ∂μ :=
      integral_mono_ae hAi (hsum.const_mul C) hpt
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _
        (fun a _ => integrable_finsetSum _ fun b _ => hEi a b)]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      exact integral_finsetSum _ (fun b _ => hEi a b)
end Matrix
