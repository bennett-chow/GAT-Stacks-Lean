/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.MeanGram
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient

/-! Positive triangular normalization for actual Riemannian gradient fields.
The measure may be any probability measure, including normalized ball volume.
The output acts on the functions themselves through the canonical gradient. -/

noncomputable section

namespace DifferentialGeometry
open Bundle Manifold Matrix Finset MeasureTheory
open Geometry.Operator Geometry.Connection
open scoped Manifold ContDiff
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual metric Gram matrix of any finite family of tangent vectors is
positive semidefinite, including linearly dependent families. -/
theorem SmoothRiemannianMetric.gramMatrix_posSemidef
    (g : SmoothRiemannianMetric I M) (x : M) {k : ℕ}
    (v : Fin k → TangentSpace I x) :
    Matrix.PosSemidef (fun i j => g.inner x (v i) (v j)) := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    exact g.symm x (v j) (v i)
  · intro c
    have h := metric_inner_self_nonneg g x (∑ i, c i • v i)
    have heq : star c ⬝ᵥ ((fun i j => g.inner x (v i) (v j)) *ᵥ c) =
        g.inner x (∑ i, c i • v i) (∑ i, c i • v i) := by
      simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply,
        smul_eq_mul, dotProduct, mulVec, star_trivial, mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [g.symm x (v j) (v i)]
      ring
    rwa [heq]

/-- Constant matrix row operations on differentiable functions induce the same
row operations on their gradients. -/
theorem gradFun_matrix_rows [Module.Finite ℝ E'] (g : SmoothRiemannianMetric I M)
    {k l : ℕ} (A : Matrix (Fin l) (Fin k) ℝ) (u : Fin k → M → ℝ) {x : M}
    (hu : ∀ j, MDifferentiableAt I 𝓘(ℝ, ℝ) (u j) x) (i : Fin l) :
    gradFun g (fun y => ∑ j, A i j * u j y) x = ∑ j, A i j • gradFun g (u j) x := by
  have hrows : (fun y => ∑ j, A i j * u j y) = ∑ j, A i j • u j := by
    funext y
    simp
  rw [hrows, gradFun_finset g _ _ (fun j _ => (hu j).const_smul (A i j))]
  exact Finset.sum_congr rfl fun j _ => Geometry.Connection.gradFun_const_smul g (A i j) (hu j)

/-- The row convention for transforming a metric Gram matrix is A G Aᵀ. -/
theorem SmoothRiemannianMetric.gramMatrix_matrix_rows
    (g : SmoothRiemannianMetric I M) (x : M) {k l : ℕ}
    (v : Fin k → TangentSpace I x) (A : Matrix (Fin l) (Fin k) ℝ) :
    (fun i j => g.inner x (∑ a, A i a • v a) (∑ b, A j b • v b)) =
      A * Matrix.of (fun a b => g.inner x (v a) (v b)) * A.transpose := by
  ext i j
  simp only [map_sum, _root_.sum_apply, map_smul,
    _root_.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.of_apply, Matrix.transpose_apply, mul_sum, sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring
end DifferentialGeometry

namespace DifferentialGeometry
open Bundle Manifold Matrix Finset MeasureTheory
open Geometry.Operator
open scoped Manifold ContDiff
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [Module.Finite ℝ E']
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [MeasurableSpace M] {μ : Measure M} [IsProbabilityMeasure μ]

/-- Relative mean-square control of the actual gradient Gram entries produces
positive triangular row operations whose transformed functions have exactly
orthonormal averaged gradients. No absolute volume lower bound is used. -/
theorem exists_lower_triangular_averaged_gradient_normalization
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ i, MDifferentiable I 𝓘(ℝ, ℝ) (u i)) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : (k : ℝ) * ε < 1)
    (hmem : ∀ i j, MemLp (fun x =>
      g.inner x (gradFun g (u i) x) (gradFun g (u j) x) - if i = j then 1 else 0) 2 μ)
    (herror : ∀ i j, (∫ x,
      (g.inner x (gradFun g (u i) x) (gradFun g (u j) x) - if i = j then 1 else 0) ^ 2
        ∂μ) ≤ ε ^ 2) :
    ∃ A : Matrix (Fin k) (Fin k) ℝ,
      A.IsLowerTriangular ∧ (∀ i, 0 < A i i) ∧ 0 < A.det ∧ ∀ i j,
      (∫ x, g.inner x (gradFun g (fun y => ∑ a, A i a * u a y) x)
        (gradFun g (fun y => ∑ b, A j b * u b y) x) ∂μ) = if i = j then 1 else 0 := by
  let F : M → Matrix (Fin k) (Fin k) ℝ :=
    fun x i j => g.inner x (gradFun g (u i) x) (gradFun g (u j) x)
  have hpsd : ∀ᵐ x ∂μ, (F x).PosSemidef :=
    Filter.Eventually.of_forall fun x => g.gramMatrix_posSemidef x _
  obtain ⟨A, hAt, hAp, hdet, hA⟩ :=
    Matrix.exists_lower_triangular_normalization_of_mean_sq_error F hpsd hε hsmall hmem herror
  have hint (i j) : Integrable (fun x => F x i j) μ := by
    simpa only [Pi.add_def, sub_add_cancel] using
      ((hmem i j).integrable (by norm_num)).add (integrable_const (if i = j then 1 else 0))
  refine ⟨A, hAt, hAp, hdet, fun i j => ?_⟩
  have hm := congrArg (fun T : Matrix (Fin k) (Fin k) ℝ => T i j)
    (Matrix.integral_congruence F hint A)
  change A * Matrix.of (fun i j => ∫ x, F x i j ∂μ) * A.transpose = 1 at hA
  rw [hA] at hm
  change (∫ x, (A * F x * A.transpose) i j ∂μ) = if i = j then 1 else 0 at hm
  rw [← hm]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    exact (congrArg₂ (fun v w => g.inner x v w)
      (gradFun_matrix_rows g A u (fun a => hu a x) i)
      (gradFun_matrix_rows g A u (fun b => hu b x) j)).trans
      (congrArg (fun T : Matrix (Fin k) (Fin k) ℝ => T i j)
        (g.gramMatrix_matrix_rows x (fun a => gradFun g (u a) x) A))
end DifferentialGeometry
