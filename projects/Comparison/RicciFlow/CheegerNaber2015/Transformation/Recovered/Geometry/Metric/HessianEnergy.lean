/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianRows
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.TensorRows
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.GramBounds
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Invariant Hessian energy estimates under actual matrix row operations. -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Matrix Finset MeasureTheory
open Geometry.Operator Geometry.Connection Tensor0SBundle
open scoped Manifold ContDiff Matrix.Norms.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open scoped Matrix.Module in
/-- The invariant Hessian norm of an original component is controlled by the
inverse matrix norm and the sum of the transformed Hessian energies. -/
theorem normSq_hessTensorAt_le_inv_norm_sq_mul_sum
    (g : SmoothRiemannianMetric I M) {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (hA : IsUnit A) (u : Fin k → M → ℝ) {x : M}
    (hu : ∀ b, ContMDiffAt I 𝓘(ℝ, ℝ) 2 (u b) x) (i : Fin k) :
    normSq0S g x 2 (hessTensorAt g (u i) x) ≤ ‖A⁻¹‖ ^ 2 *
      ∑ j, normSq0S g x 2 (hessTensorAt g (fun y => ∑ b, A j b * u b y) x) := by
  let T : Fin k → Tensor0SSpace 2 I x := fun b => hessTensorAt g (u b) x
  have hinv : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have heq : A⁻¹ • (A • T) = T := by rw [← mul_smul, hinv, one_smul]
  have hrow : hessTensorAt g (u i) x =
      ∑ j, A⁻¹ i j • hessTensorAt g (fun y => ∑ b, A j b * u b y) x := by
    simp_rw [hessTensorAt_matrix_rows g A u hu]
    exact (congrFun heq i).symm
  have hsum : (∑ j, (A⁻¹ i j) ^ 2) ≤ ‖A⁻¹‖ ^ 2 := by
    calc
      _ = ∑ j, ‖A⁻¹ i j‖ ^ 2 := by simp only [Real.norm_eq_abs, sq_abs]
      _ ≤ (∑ j, ‖A⁻¹ i j‖) ^ 2 := sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _
      _ ≤ ‖A⁻¹‖ ^ 2 := (sq_le_sq₀ (sum_nonneg fun j _ => norm_nonneg _)
        (norm_nonneg _)).mpr (sum_norm_row_le_linfty_opNorm A⁻¹ i)
  rw [hrow]
  exact (normSq0S_sum_smul_le g x (A⁻¹ i) _).trans
    (mul_le_mul_of_nonneg_right hsum (sum_nonneg fun j _ => normSq0S_nonneg g x 2 _))

/-- Integrating the actual Hessian row estimate gives the same bound for any
measure, including normalized restrictions to collapsed balls. -/
theorem integral_normSq_hessTensorAt_le_inv_norm_sq_mul_sum
    [MeasurableSpace M] (g : SmoothRiemannianMetric I M) {μ : Measure M} {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (hA : IsUnit A) (u : Fin k → M → ℝ)
    (hu : ∀ᵐ x ∂μ, ∀ b, ContMDiffAt I 𝓘(ℝ, ℝ) 2 (u b) x)
    (hmem : ∀ j, Integrable (fun x =>
      normSq0S g x 2 (hessTensorAt g (fun y => ∑ b, A j b * u b y) x)) μ)
    (i : Fin k) (hi : Integrable (fun x => normSq0S g x 2 (hessTensorAt g (u i) x)) μ) :
    (∫ x, normSq0S g x 2 (hessTensorAt g (u i) x) ∂μ) ≤
      ‖A⁻¹‖ ^ 2 * ∑ j, ∫ x,
        normSq0S g x 2 (hessTensorAt g (fun y => ∑ b, A j b * u b y) x) ∂μ := by
  calc
    _ ≤ ∫ x, ‖A⁻¹‖ ^ 2 * ∑ j,
        normSq0S g x 2 (hessTensorAt g (fun y => ∑ b, A j b * u b y) x) ∂μ := by
      apply integral_mono_ae hi ((integrable_finsetSum _ (fun j _ => hmem j)).const_mul _)
      exact hu.mono fun x hx => normSq_hessTensorAt_le_inv_norm_sq_mul_sum g A hA u hx i
    _ = _ := by rw [integral_const_mul, integral_finsetSum _ (fun j _ => hmem j)]
end DifferentialGeometry
