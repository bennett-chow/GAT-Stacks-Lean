/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse

/-! # Log determinant at the observation metric -/
noncomputable section
open Matrix
namespace DifferentialGeometry.PDE.RicciFlow

/-- Compare any finite list of real positive definite matrices
with the identity at the observation point. The coefficients
of the forms and the weights of the logarithms differ by the
clock slopes. Diagonal control in this frame suffices. -/
def nativeDiscClockTraceContract : Prop :=
  ∀ {ι : Type*} [Fintype ι] {d : ℕ} (G : ι → Matrix (Fin d) (Fin d) ℝ) (a l : ι → ℝ),
    (∀ i, (G i).PosDef) → (∀ i, 0 ≤ a i) → (∀ i, 0 < l i) → (∑ i, a i * l i) = 1 →
    (∀ j, (∑ i, a i * G i j j) ≤ 1) →
    (∑ i, a i * l i * (Real.log (G i).det - d * Real.log (l i))) ≤ 0

private lemma clock_log_trace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (h : A.PosDef) (l : ℝ) (hl : 0 < l) :
    l * (Real.log A.det - d * Real.log l) ≤ (∑ j, A j j) - d * l := by
  let z := h.isHermitian.eigenvalues
  have hz (j) : 0 < z j := h.eigenvalues_pos j
  have he : A.det = ∏ j, z j := by
    simpa only [z, RCLike.ofReal_real_eq_id, id_eq] using h.isHermitian.det_eq_prod_eigenvalues
  have ht : (∑ j, A j j) = ∑ j, z j := by
    simpa only [z, RCLike.ofReal_real_eq_id, id_eq, Matrix.trace, Matrix.diag_apply] using
      h.isHermitian.trace_eq_sum_eigenvalues
  rw [he, ht, Real.log_prod (fun j _ => (hz j).ne')]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => show
      l * (Real.log (z j) - Real.log l) ≤ z j - l from by
    have h₁ := Real.log_le_sub_one_of_pos (div_pos (hz j) hl)
    rw [Real.log_div (hz j).ne' hl.ne'] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ hl.le
    rwa [mul_sub l (z j / l) 1, mul_div_cancel₀ _ hl.ne', mul_one] at h₂)
  simpa only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using hsum

/-- Each clock uses its own spectrum in the common frame.
The trace sum uses only the given diagonal inequalities. -/
theorem native_disc_clock_trace : nativeDiscClockTraceContract := by
  intro ι _ d G a l hg ha hl hw hd
  calc
    _ ≤ ∑ i, a i * ((∑ j, G i j j) - d * l i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (clock_log_trace _ (hg i) _ (hl i)) (ha i)
    _ = (∑ j, ∑ i, a i * G i j j) - d * (∑ i, a i * l i) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ 0 := by
      rw [hw, mul_one, sub_nonpos]
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hd j)

end DifferentialGeometry.PDE.RicciFlow
end
