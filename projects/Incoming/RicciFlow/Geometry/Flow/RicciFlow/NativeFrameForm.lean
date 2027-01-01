/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAffineVolume

/-! # Hermitian contraction in the horizontal frame -/
noncomputable section
open scoped ComplexConjugate
open Matrix
namespace DifferentialGeometry.PDE.RicciFlow

/-- Evaluate the coordinate quadratic on the actual linear
combination in the ambient complex inner product space. -/
def nativeFrameFormContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} (v : Fin d → E) (w : E), Orthonormal ℂ v →
    ∀ (a b : ℝ) (p : Fin d → ℂ),
    let u := fun i => inner ℂ (v i) w
    let M := (a : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
      (b : ℂ) • vecMulVec u (fun i => conj (u i))
    let y := ∑ i, p i • v i
    (fun i => conj (p i)) ⬝ᵥ (M *ᵥ p) =
      ((a * ‖y‖ ^ 2 - b * ‖inner ℂ y w‖ ^ 2 : ℝ) : ℂ)

/-- The right-hand scalar contraction is the conjugate of the
left one. The two together give the full projection square. -/
theorem native_frame_form : nativeFrameFormContract := by
  intro E _ _ d v w hv a b p u M y
  have hj : (fun i => conj (p i)) ⬝ᵥ p = (‖y‖ : ℂ) ^ 2 := by
    exact (hv.inner_sum p p Finset.univ).symm.trans (inner_self_eq_norm_sq_to_K y)
  have hl : (fun i => conj (p i)) ⬝ᵥ u = inner ℂ y w := by
    simp only [y, sum_inner, inner_smul_left, dotProduct, u]
  have hr : (fun i => conj (u i)) ⬝ᵥ p = inner ℂ w y := by
    simp only [y, inner_sum, inner_smul_right, dotProduct, u, inner_conj_symm, mul_comm]
  have hk : (fun i => conj (p i)) ⬝ᵥ (vecMulVec u (fun i => conj (u i)) *ᵥ p) =
      (‖inner ℂ y w‖ : ℂ) ^ 2 := by
    rw [vecMulVec_mulVec, dotProduct_smul, hl, hr]
    change inner ℂ y w * inner ℂ w y = _
    rw [← inner_conj_symm w y, Complex.mul_conj']
  unfold M
  rw [sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, hj, hk]
  simp only [smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]

end DifferentialGeometry.PDE.RicciFlow
end
