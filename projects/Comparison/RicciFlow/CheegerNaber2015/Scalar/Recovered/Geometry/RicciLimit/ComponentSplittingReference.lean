/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Splitting.Component
import Mathlib.LinearAlgebra.Matrix.Block

/-! A single reference map for all positive triangular splitting normalizations. -/
noncomputable section
open Matrix Finset
namespace Matrix
variable {k : ℕ}

private theorem component_reference_mul_diagonal
    {A B : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsLowerTriangular)
    (hB : B.IsLowerTriangular) (a : Fin k) : (A * B) a a = A a a * B a a := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single a
  · intro b _ hba
    rcases lt_or_gt_of_ne hba with h | h
    · rw [hB h, mul_zero]
    · rw [hA h, zero_mul]
  · simp

private theorem component_reference_product_positive
    {A B : Matrix (Fin k) (Fin k) ℝ}
    (hAt : A.IsLowerTriangular) (hAp : ∀ a, 0 < A a a)
    (hBt : B.IsLowerTriangular) (hBp : ∀ a, 0 < B a a) :
    (A * B).IsLowerTriangular ∧ ∀ a, 0 < (A * B) a a := by
  refine ⟨hAt.mul hBt, fun a => ?_⟩
  rw [component_reference_mul_diagonal hAt hBt]
  exact mul_pos (hAp a) (hBp a)

private theorem component_reference_inverse_positive
    {A : Matrix (Fin k) (Fin k) ℝ}
    (hAt : A.IsLowerTriangular) (hAp : ∀ a, 0 < A a a) :
    A⁻¹.IsLowerTriangular ∧ (∀ a, 0 < A⁻¹ a a) ∧ A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 := by
  have hdet : 0 < A.det := by
    rw [Matrix.det_of_isLowerTriangular A hAt]
    exact Finset.prod_pos fun a _ => hAp a
  let : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hdet.ne')
  have ht : A⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hAt
  have hm : A * A⁻¹ = 1 := Matrix.mul_inv_of_invertible A
  refine ⟨ht, ?_, hm, Matrix.inv_mul_of_invertible A⟩
  intro a
  have hprod : A a a * A⁻¹ a a = 1 := by
    simpa only [component_reference_mul_diagonal hAt ht, Matrix.one_apply_eq] using
      congrArg (fun B : Matrix (Fin k) (Fin k) ℝ => B a a) hm
  nlinarith [hAp a]
end Matrix

open Bundle Manifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Good triangular changes on every radius can be expressed on one reference
map with identity normalization at radius two. Failure at radius one is retained. -/
theorem exists_componentSplitting_reference_normalization
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {x : M} {R ε : ℝ} (hR : 2 ≤ R)
    (hgood : ∀ r ∈ Icc (2 : ℝ) R,
      ∃ A : Matrix (Fin k) (Fin k) ℝ, A.IsLowerTriangular ∧
        (∀ a, 0 < A a a) ∧ IsComponentSplittingOnBall g
          (fun a y => ∑ b, A a b * u b y) x r ε) :
    ∃ (A₀ : Matrix (Fin k) (Fin k) ℝ) (B : ℝ → Matrix (Fin k) (Fin k) ℝ),
      A₀.IsLowerTriangular ∧ (∀ a, 0 < A₀ a a) ∧ B 2 = 1 ∧
      (let v := fun a y => ∑ b, A₀ a b * u b y
       ((¬∃ A : Matrix (Fin k) (Fin k) ℝ, A.IsLowerTriangular ∧
         (∀ a, 0 < A a a) ∧ IsComponentSplittingOnBall g
           (fun a y => ∑ b, A a b * u b y) x 1 ε) →
        ¬∃ C : Matrix (Fin k) (Fin k) ℝ, C.IsLowerTriangular ∧
         (∀ a, 0 < C a a) ∧ IsComponentSplittingOnBall g
           (fun a y => ∑ b, C a b * v b y) x 1 ε) ∧
       ∀ r ∈ Icc (2 : ℝ) R, (B r).IsLowerTriangular ∧
         (∀ a, 0 < B r a a) ∧ IsComponentSplittingOnBall g
           (fun a y => ∑ b, B r a b * v b y) x r ε) := by
  classical
  let A (r : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
    if hr : r ∈ Icc (2 : ℝ) R then Classical.choose (hgood r hr) else 1
  have hA (r : ℝ) (hr : r ∈ Icc (2 : ℝ) R) :
      (A r).IsLowerTriangular ∧ (∀ a, 0 < A r a a) ∧
      IsComponentSplittingOnBall g (fun a y => ∑ b, A r a b * u b y) x r ε := by
    simpa only [A, dite_eq_left hr] using Classical.choose_spec (hgood r hr)
  have hA₂ := hA 2 ⟨le_rfl, hR⟩
  obtain ⟨hIt, hIp, hAI, hIA⟩ :=
    Matrix.component_reference_inverse_positive hA₂.1 hA₂.2.1
  have hcomp (C D : Matrix (Fin k) (Fin k) ℝ) :
      (fun a y => ∑ b, C a b * (∑ j, D b j * u j y)) =
        (fun a y => ∑ b, (C * D) a b * u b y) := by
    funext a y
    exact congrFun (Matrix.mulVec_mulVec (fun b => u b y) C D) a
  refine ⟨A 2, fun r => A r * (A 2)⁻¹, hA₂.1, hA₂.2.1, hAI, ?_⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · intro hfail
    rintro ⟨C, hCt, hCp, hC⟩
    obtain ⟨hPt, hPp⟩ := Matrix.component_reference_product_positive hCt hCp hA₂.1 hA₂.2.1
    exact hfail ⟨C * A 2, hPt, hPp, by simpa only [hcomp] using hC⟩
  · intro r hr
    have hAr := hA r hr
    obtain ⟨hBt, hBp⟩ := Matrix.component_reference_product_positive hAr.1 hAr.2.1 hIt hIp
    refine ⟨hBt, hBp, ?_⟩
    simpa only [hcomp, Matrix.mul_assoc, hIA, Matrix.mul_one] using hAr.2.2
end DifferentialGeometry
