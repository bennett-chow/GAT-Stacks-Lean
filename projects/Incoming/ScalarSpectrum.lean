/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar equation.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Real Gram determinants in the positive-time equation

For a real Gram matrix G in dimension m = 2n set r = (det G)^(1/m).
The n equal factors r have the prescribed product √(det G). Their
sum is at most the complex trace, which is half the real trace.
This calculation is pointwise and requires no choice of eigenvectors
depending on the point.
-/

noncomputable section
namespace MMPCheck

variable {m n : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}

/-- The real version of the spectral AM–GM bound. -/
theorem scalar_gram_amgm (hG : G.PosDef) (hm : 0 < m) :
    (m : ℝ) * G.det ^ ((m : ℝ)⁻¹) ≤ ∑ i, G i i := by
  let z := hG.isHermitian.eigenvalues
  have hz (i) : 0 < z i := hG.eigenvalues_pos i
  have he : G.det = ∏ i, z i := by
    simpa only [z, RCLike.ofReal_real_eq_id, id_eq] using hG.isHermitian.det_eq_prod_eigenvalues
  have ht : (∑ i, G i i) = ∑ i, z i := by
    simpa only [z, RCLike.ofReal_real_eq_id, id_eq, Matrix.trace, Matrix.diag_apply] using
      hG.isHermitian.trace_eq_sum_eigenvalues
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin m => (1 : ℝ)) z
    (fun _ _ => zero_le_one) (by simpa using hm') (fun i _ => (hz i).le)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  rw [he, ht, mul_comm]
  exact (le_div_iff₀ hm').mp h

/-- The factors used for the speed need only an upper bound for their
sum. Their product is exactly the real volume density in the chart. -/
theorem scalar_matrix_factors (hG : G.PosDef) (hn : 0 < n) (hm : m = 2 * n) :
    let e : Fin n → ℝ := fun _ => G.det ^ ((m : ℝ)⁻¹)
    (∀ i, 0 < e i) ∧ (∏ i, e i) = Real.sqrt G.det ∧
      2 * (∑ i, e i) ≤ ∑ i, G i i := by
  intro e
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (m : ℝ) = 2 * (n : ℝ) := by rw [hm, Nat.cast_mul, Nat.cast_ofNat]
  have hpos := hG.det_pos
  refine ⟨fun _ => Real.rpow_pos_of_pos hpos _, ?_, ?_⟩
  · simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow : (m : ℝ)⁻¹ * n = 1 / 2 := by
      rw [hm']
      field_simp
    rw [← Real.rpow_mul_natCast hpos.le, hpow, Real.sqrt_eq_rpow]
  · simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ← hm']
    exact scalar_gram_amgm hG (by rw [hm]; exact Nat.mul_pos (by decide) hn)

end MMPCheck
end
