/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the pulled back volume in ambient coordinates.
-/
import RealBlockGram
import RicciFlow.Analysis.Complex.ComplexTopFormIntegral
import Mathlib.Analysis.Matrix.PosDef

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff ENNReal
namespace MMPCheck

open Matrix
open scoped Matrix ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m d : ℕ}

/-- The diagonal pairing determines all entries of the real symmetric
form. The complex differential A need not be injective. -/
theorem polarized_pair (b : E → E → ℝ) (hs : ∀ u v, b u v = b v u)
    (ha : ∀ u v w, b (u + v) w = b u w + b v w)
    (A : E →L[ℂ] (Fin m → ℂ)) {H : Matrix (Fin m) (Fin m) ℂ} (hh : H.IsHermitian)
    (he : ∀ u, b u u = (star (A u) ⬝ᵥ (H *ᵥ A u)).re) (u v : E) :
    b u v = (star (A u) ⬝ᵥ (H *ᵥ A v)).re := by
  have h := he (u + v)
  rw [ha, hs u (u + v), hs v (u + v), ha, ha, hs v u, he, he, map_add,
    star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    ← hh.star_dotProduct_mulVec_comm (A u) (A v)] at h
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re] at h
  linarith

/-- Evaluate the real pairing in the ordered real and imaginary directions. -/
theorem real_pair_matrix (b : E → E → ℝ) (hs : ∀ u v, b u v = b v u)
    (ha : ∀ u v w, b (u + v) w = b u w + b v w)
    (A : E →L[ℂ] (Fin m → ℂ)) {H : Matrix (Fin m) (Fin m) ℂ} (hh : H.IsHermitian)
    (he : ∀ u, b u u = (star (A u) ⬝ᵥ (H *ᵥ A u)).re)
    (v : Module.Basis (Fin d) ℂ E) :
    let D := Matrix.of fun i j => A (v j) i
    let B := ComplexManifold.complexRealBasis v
    (Matrix.of fun i j => b (B i) (B j)) = realBlock (Dᴴ * H * D) := by
  intro D B
  have hg (i j : Fin d) : (Dᴴ * H * D) i j = star (A (v i)) ⬝ᵥ H *ᵥ A (v j) := by
    rw [Matrix.mul_assoc]
    rfl
  ext i j
  obtain ⟨⟨k, r⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨l, s⟩, rfl⟩ := finProdFinEquiv.surjective j
  dsimp only [B]
  rw [Matrix.of_apply, ComplexManifold.complexRealBasis_apply,
    ComplexManifold.complexRealBasis_apply, polarized_pair b hs ha A hh he,
    map_smul, map_smul, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← hg]
  simp only [realBlock, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.of_apply, Algebra.leftMulMatrix_complex]
  fin_cases r <;> fin_cases s <;> simp [Complex.coe_basisOneI]

end MMPCheck
end
