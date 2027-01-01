/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePathSquare

/-! # Density on a horizontal complex plane -/
noncomputable section
open scoped ComplexConjugate
open Matrix
namespace DifferentialGeometry.PDE.RicciFlow

/-- The rank-one change of a positive scalar matrix in an
orthonormal frame of any positive complex dimension. -/
def nativePlaneDensityContract : Prop :=
  ∀ {n : ℕ} (u : Fin (n + 1) → ℂ) (a b : ℝ), 0 < a →
    ((a : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) -
      (b : ℂ) • vecMulVec u (fun i => conj (u i))).det =
        ((a ^ n * (a - b * ∑ i, ‖u i‖ ^ 2) : ℝ) : ℂ)

/-- Pull the scalar out before applying the determinant lemma.
The Hermitian contraction is the sum of the squared norms. -/
theorem native_plane_density : nativePlaneDensityContract := by
  intro n u a b ha
  let v := fun i => conj (u i)
  let c := -(b : ℂ) / (a : ℂ)
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have he : (a : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) -
      (b : ℂ) • vecMulVec u v =
      (a : ℂ) • (1 + vecMulVec (c • u) v) := by
    have hc : (a : ℂ) * c = -(b : ℂ) := mul_div_cancel₀ _ ha'
    rw [smul_add, smul_vecMulVec, smul_smul, hc, neg_smul, sub_eq_add_neg]
  have hd : v ⬝ᵥ u = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, v, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
  rw [he, det_smul, Fintype.card_fin, vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hd, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_mul, pow_succ]
  unfold c
  field_simp
  ring

end DifferentialGeometry.PDE.RicciFlow
end
