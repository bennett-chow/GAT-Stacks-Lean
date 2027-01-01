/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGram
import Mathlib.LinearAlgebra.Matrix.Module
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.GramBounds

/-! Pointwise estimates for the actual metric gradients under matrix row operations. -/
noncomputable section
open scoped Matrix.Norms.Operator
namespace Matrix
open Finset
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem norm_row_smul_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin k → V) {L : ℝ} (hL : ∀ j, ‖v j‖ ≤ L) (i : Fin k) :
    ‖∑ j, A i j • v j‖ ≤ ‖A‖ * L := by
  have hL0 : 0 ≤ L := (norm_nonneg (v i)).trans (hL i)
  have hrow := sum_norm_row_le_linfty_opNorm A i
  calc
    ‖∑ j, A i j • v j‖ ≤ ∑ j, ‖A i j • v j‖ := norm_sum_le _ _
    _ = ∑ j, ‖A i j‖ * ‖v j‖ := by simp only [norm_smul]
    _ ≤ ∑ j, ‖A i j‖ * L := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hL j) (norm_nonneg _)
    _ = (∑ j, ‖A i j‖) * L := (sum_mul _ _ _).symm
    _ ≤ ‖A‖ * L := mul_le_mul_of_nonneg_right hrow hL0

open scoped Matrix.Module in
private theorem norm_le_inv_norm_mul_of_rows {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (hA : IsUnit A) (v : Fin k → V) {L : ℝ}
    (hL : ∀ j, ‖∑ b, A j b • v b‖ ≤ L) (i : Fin k) :
    ‖v i‖ ≤ ‖A⁻¹‖ * L := by
  have hinv : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have heq : A⁻¹ • (A • v) = v := by rw [← mul_smul, hinv, one_smul]
  calc
    ‖v i‖ = ‖(A⁻¹ • (A • v)) i‖ := by rw [heq]
    _ ≤ ‖A⁻¹‖ * L := norm_row_smul_le A⁻¹ (A • v) hL i
end Matrix

namespace DifferentialGeometry
open Bundle Manifold Matrix Finset
open Geometry.Operator
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A bound for every transformed gradient controls the original gradients
with the exact ℓ∞ operator norm of the inverse matrix. -/
theorem sqrt_inner_gradFun_le_inv_norm_mul_of_matrix_rows
    (g : SmoothRiemannianMetric I M) {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (hA : IsUnit A) (u : Fin k → M → ℝ) {x : M}
    (hu : ∀ j, MDifferentiableAt I 𝓘(ℝ, ℝ) (u j) x) {L : ℝ}
    (hL : ∀ j, Real.sqrt (g.inner x
      (gradFun g (fun y => ∑ b, A j b * u b y) x)
      (gradFun g (fun y => ∑ b, A j b * u b y) x)) ≤ L) (i : Fin k) :
    Real.sqrt (g.inner x (gradFun g (u i) x) (gradFun g (u i) x)) ≤ ‖A⁻¹‖ * L := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  change ‖gradFun g (u i) x‖ ≤ ‖A⁻¹‖ * L
  apply Matrix.norm_le_inv_norm_mul_of_rows A hA (fun b => gradFun g (u b) x) ?_ i
  intro j
  rw [← gradFun_matrix_rows g A u hu j]
  exact hL j
end DifferentialGeometry
