/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.ComponentSplittingRescaling
import Mathlib.LinearAlgebra.Matrix.Block

/-! Positive triangular normalization is invariant under changes of reference coordinates. -/
noncomputable section
open Matrix Finset
namespace Matrix
variable {k : ℕ}

private theorem transport_mul_diagonal {A B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) (a : Fin k) :
    (A * B) a a = A a a * B a a := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single a
  · intro b _ hba
    rcases lt_or_gt_of_ne hba with h | h
    · rw [hB h, mul_zero]
    · rw [hA h, zero_mul]
  · simp

private theorem transport_product_positive {A B : Matrix (Fin k) (Fin k) ℝ}
    (hAt : A.IsLowerTriangular) (hAp : ∀ a, 0 < A a a)
    (hBt : B.IsLowerTriangular) (hBp : ∀ a, 0 < B a a) :
    (A * B).IsLowerTriangular ∧ ∀ a, 0 < (A * B) a a := by
  refine ⟨hAt.mul hBt, fun a => ?_⟩
  rw [transport_mul_diagonal hAt hBt]
  exact mul_pos (hAp a) (hBp a)

private theorem transport_inverse_positive {A : Matrix (Fin k) (Fin k) ℝ}
    (hAt : A.IsLowerTriangular) (hAp : ∀ a, 0 < A a a) :
    A⁻¹.IsLowerTriangular ∧ (∀ a, 0 < A⁻¹ a a) ∧ A⁻¹ * A = 1 := by
  have hdet : 0 < A.det := by
    rw [Matrix.det_of_isLowerTriangular A hAt]
    exact Finset.prod_pos fun a _ => hAp a
  let : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hdet.ne')
  have ht : A⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hAt
  refine ⟨ht, ?_, Matrix.inv_mul_of_invertible A⟩
  intro a
  have hprod : A a a * A⁻¹ a a = 1 := by
    simpa only [transport_mul_diagonal hAt ht, Matrix.one_apply_eq] using
      congrArg (fun B : Matrix (Fin k) (Fin k) ℝ => B a a) (Matrix.mul_inv_of_invertible A)
  nlinarith [hAp a]
end Matrix

open Bundle Manifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Existence of a positive triangular splitting normalization is unchanged by
any fixed positive triangular change of reference coordinates. The same radius
and error are retained, and no smoothness or splitting of the original map is assumed. -/
theorem exists_componentSplitting_triangular_matrix_iff
    {g : SmoothRiemannianMetric I M} {k : ℕ} (u : Fin k → M → ℝ)
    {o : M} {r ε : ℝ} (A : Matrix (Fin k) (Fin k) ℝ)
    (hAt : A.IsLowerTriangular) (hAp : ∀ a, 0 < A a a) :
    (∃ B : Matrix (Fin k) (Fin k) ℝ, B.IsLowerTriangular ∧
      (∀ a, 0 < B a a) ∧ IsComponentSplittingOnBall g
        (fun a y => ∑ b, B a b * (∑ c, A b c * u c y)) o r ε) ↔
    ∃ C : Matrix (Fin k) (Fin k) ℝ, C.IsLowerTriangular ∧
      (∀ a, 0 < C a a) ∧ IsComponentSplittingOnBall g
        (fun a y => ∑ b, C a b * u b y) o r ε := by
  have hcomp (B C : Matrix (Fin k) (Fin k) ℝ) :
      (fun a y => ∑ b, B a b * (∑ c, C b c * u c y)) =
        (fun a y => ∑ b, (B * C) a b * u b y) := by
    funext a y
    exact congrFun (Matrix.mulVec_mulVec (fun b => u b y) B C) a
  constructor
  · rintro ⟨B, hBt, hBp, hB⟩
    obtain ⟨hCt, hCp⟩ := Matrix.transport_product_positive hBt hBp hAt hAp
    exact ⟨B * A, hCt, hCp, by simpa only [hcomp] using hB⟩
  · rintro ⟨C, hCt, hCp, hC⟩
    obtain ⟨hIt, hIp, hIA⟩ := Matrix.transport_inverse_positive hAt hAp
    obtain ⟨hBt, hBp⟩ := Matrix.transport_product_positive hCt hCp hIt hIp
    refine ⟨C * A⁻¹, hBt, hBp, ?_⟩
    simpa only [hcomp, Matrix.mul_assoc, hIA, Matrix.mul_one] using hC

end Normed
section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Centering, actual metric scaling, and a positive triangular reference change
preserve existence of a splitting normalization with the same tolerance. -/
theorem exists_componentSplitting_triangular_centered_scaling_iff
    {g : SmoothRiemannianMetric I M} {k : ℕ} (u : Fin k → M → ℝ)
    (b : Fin k → ℝ) {o : M} {r ε c : ℝ} (hc : 0 < c)
    (A : Matrix (Fin k) (Fin k) ℝ)
    (hAt : A.IsLowerTriangular) (hAp : ∀ a, 0 < A a a) :
    (∃ B : Matrix (Fin k) (Fin k) ℝ, B.IsLowerTriangular ∧
      (∀ a, 0 < B a a) ∧ IsComponentSplittingOnBall (scaleMetric c hc g)
        (fun a y => ∑ j, B a j * (∑ d, A j d * (Real.sqrt c * (u d y - b d))))
        o (Real.sqrt c * r) ε) ↔
    ∃ C : Matrix (Fin k) (Fin k) ℝ, C.IsLowerTriangular ∧
      (∀ a, 0 < C a a) ∧ IsComponentSplittingOnBall g
        (fun a y => ∑ j, C a j * u j y) o r ε := by
  rw [exists_componentSplitting_triangular_matrix_iff
    (fun a y => Real.sqrt c * (u a y - b a)) A hAt hAp]
  constructor
  · rintro ⟨C, hCt, hCp, hC⟩
    exact ⟨C, hCt, hCp, (componentSplitting_matrix_centered_scaling_iff C b hc).mp hC⟩
  · rintro ⟨C, hCt, hCp, hC⟩
    exact ⟨C, hCt, hCp, (componentSplitting_matrix_centered_scaling_iff C b hc).mpr hC⟩
end Inner
end DifferentialGeometry
