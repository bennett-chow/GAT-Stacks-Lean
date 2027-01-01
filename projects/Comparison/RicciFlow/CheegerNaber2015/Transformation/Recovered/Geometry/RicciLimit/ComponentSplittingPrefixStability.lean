/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingMatrixStability
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Logic.Equiv.Fin.Basic

/-! Extend a prefix normalization while preserving the last coordinate. -/
noncomputable section
open Finset
open scoped Matrix.Norms.Operator NNReal
namespace Matrix
private theorem exists_prefix_extension {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (hAt : A.IsLowerTriangular) (hAp : ∀ a, 0 < A a a) :
    ∃ B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
      B.IsLowerTriangular ∧ (∀ a, 0 < B a a) ∧ ‖B - 1‖ ≤ ‖A - 1‖ ∧
      ∀ z : Fin (k + 1) → ℝ,
        B *ᵥ z = Fin.snoc (A *ᵥ (z ∘ Fin.castSucc)) (z (Fin.last k)) := by
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
  have haa (a b : Fin k) : B a.castSucc b.castSucc = A a b := by
    simp [B, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hal (a : Fin k) : B a.castSucc (Fin.last k) = 0 := by
    simp [B, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hla (a : Fin k) : B (Fin.last k) a.castSucc = 0 := by
    simp [B, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hll : B (Fin.last k) (Fin.last k) = 1 := by
    simp [B, Matrix.reindex_apply, Matrix.submatrix_apply]
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    change a < b at hab
    revert hab
    refine Fin.lastCases ?_ (fun a => ?_) a
    · intro hab
      exact (not_lt_of_ge (Fin.le_last b) hab).elim
    · refine Fin.lastCases ?_ (fun b => ?_) b
      · intro _
        exact hal a
      · intro hab
        rw [haa]
        exact hAt hab
  · intro a
    refine Fin.lastCases ?_ (fun a => ?_) a
    · rw [hll]
      norm_num
    · rw [haa]
      exact hAp a
  · have hrows (a : Fin (k + 1)) :
        (∑ b, ‖(B - 1) a b‖₊ : ℝ≥0) ≤ ‖A - 1‖₊ := by
      apply NNReal.coe_le_coe.mp
      simp only [NNReal.coe_sum, coe_nnnorm]
      refine Fin.lastCases ?_ (fun a => ?_) a
      · have hn (b : Fin k) : Fin.last k ≠ b.castSucc := (Fin.castSucc_ne_last b).symm
        simp [Fin.sum_univ_castSucc, Matrix.sub_apply, Matrix.one_apply, hla, hll, hn]
      · rw [Fin.sum_univ_castSucc]
        simpa only [Matrix.sub_apply, haa, hal, Matrix.one_apply,
          Fin.castSucc_inj, Fin.castSucc_ne_last, ite_false, sub_zero, norm_zero, add_zero] using!
          Matrix.sum_norm_row_le_linfty_opNorm (A - 1) a
    rw [Matrix.linfty_opNorm_def]
    exact_mod_cast (Finset.sup_le fun a _ => hrows a)
  · intro z
    ext a
    refine Fin.lastCases ?_ (fun a => ?_) a
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hla, hll,
        zero_mul, Finset.sum_const_zero, one_mul, zero_add, Fin.snoc_last]
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, haa, hal,
        zero_mul, add_zero, Fin.snoc_castSucc, Function.comp_apply]
end Matrix

open Bundle Manifold Set MeasureTheory Matrix
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Extend a small positive triangular prefix change by fixing the last
coordinate. The returned matrix is tied by its exact action on every vector;
its distance to identity does not increase, and actual splitting is retained. -/
theorem IsComponentSplittingOnBall.exists_prefix_matrix_extension
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin (k + 1) → M → ℝ}
    {o : M} {r δ : ℝ} (hu : IsComponentSplittingOnBall g u o r δ)
    (A : Matrix (Fin k) (Fin k) ℝ) (hAt : A.IsLowerTriangular)
    (hAp : ∀ a, 0 < A a a) (hsmall : δ + ‖A - 1‖ ≤ 1) :
    ∃ B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
      B.IsLowerTriangular ∧ (∀ a, 0 < B a a) ∧ ‖B - 1‖ ≤ ‖A - 1‖ ∧
      (∀ z : Fin (k + 1) → ℝ,
        B *ᵥ z = Fin.snoc (A *ᵥ (z ∘ Fin.castSucc)) (z (Fin.last k))) ∧
      IsComponentSplittingOnBall g (fun a y => ∑ b, B a b * u b y) o r
        (32 * ((k : ℝ) + 2) * (δ + ‖A - 1‖)) := by
  obtain ⟨B, hBt, hBp, hnorm, haction⟩ := Matrix.exists_prefix_extension A hAt hAp
  refine ⟨B, hBt, hBp, hnorm, haction, ?_⟩
  have hδ : δ ≤ δ + ‖A - 1‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hh := (hu.mono hδ).matrix_of_norm_sub_one_le hsmall B
    (hnorm.trans (le_add_of_nonneg_left hu.tolerance_pos.le))
  have he : 32 * (((k + 1 : ℕ) : ℝ) + 1) * (δ + ‖A - 1‖) =
      32 * ((k : ℝ) + 2) * (δ + ‖A - 1‖) := by push_cast; ring
  exact he ▸ hh
end DifferentialGeometry
