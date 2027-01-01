/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.Orthogonal.PolarDistance

/-! # Smooth weighted centers in the actual orthogonal Lie group

The isometry-group center is the already constructed canonical matrix center.
Its equivariance on the invertible locus is the compatibility needed when
changing a coframe in a Euclidean bundle.
-/

noncomputable section
open Function Manifold Set
open scoped Matrix.Norms.L2Operator Manifold ContDiff

namespace LinearIsometryEquiv
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- The matrix of a Euclidean isometry in the standard orthonormal basis. -/
def orthogonalMatrix (U : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) : Matrix n n ℝ :=
  Matrix.orthogonalLinearIsometryEquiv.symm U

theorem orthogonalMatrix_mem (U : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) :
    orthogonalMatrix U ∈ Matrix.orthogonalGroup n ℝ :=
  (Matrix.orthogonalLinearIsometryEquiv.symm U).property

@[simp]
theorem orthogonalMatrix_mul (U V : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) :
    orthogonalMatrix (U * V) = orthogonalMatrix U * orthogonalMatrix V := by
  simp only [orthogonalMatrix, map_mul]
  rfl

/-- Matrix entries are continuous linear coordinates of the operator inclusion. -/
theorem orthogonalMatrix_eq_euclideanCLMEquiv_symm
    (U : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) :
    orthogonalMatrix U = Matrix.euclideanCLMEquiv.symm (U : _ →L[ℝ] _) := by
  apply Matrix.euclideanCLMEquiv.injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change (Matrix.orthogonalLinearIsometryEquiv
    (Matrix.orthogonalLinearIsometryEquiv.symm U) : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) = _
  rw [MulEquiv.apply_symm_apply]

theorem contMDiff_orthogonalMatrix :
    ContMDiff
      𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n))
      𝓘(ℝ, Matrix n n ℝ) ∞ (orthogonalMatrix (n := n)) := by
  change ContMDiff _ _ _
    (fun U : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n => orthogonalMatrix U)
  simp_rw [orthogonalMatrix_eq_euclideanCLMEquiv_symm]
  exact (Matrix.euclideanCLMEquiv (n := n)).symm.toContinuousLinearMap.contMDiff.comp
      contMDiff_toContinuousLinearMap

/-- The canonical weighted polar center as an actual Euclidean linear isometry. -/
def weightedOrthogonalCenter (w : ι → ℝ)
    (B : ι → EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) :
    EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n :=
  Matrix.polarIsometry (Matrix.weightedMean w (fun i => orthogonalMatrix (B i)))

@[simp]
theorem orthogonalMatrix_weightedOrthogonalCenter (w : ι → ℝ)
    (B : ι → EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
    (hM : IsUnit (Matrix.weightedMean w (fun i => orthogonalMatrix (B i)))) :
    orthogonalMatrix (weightedOrthogonalCenter w B) =
      Matrix.weightedPolarCenter w (fun i => orthogonalMatrix (B i)) := by
  rw [orthogonalMatrix_eq_euclideanCLMEquiv_symm, weightedOrthogonalCenter,
    Matrix.polarIsometry_toCLM hM, ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- The center is equivariant under both changes of orthonormal coordinates. -/
theorem weightedOrthogonalCenter_mul_mul (w : ι → ℝ)
    (B : ι → EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
    (hM : IsUnit (Matrix.weightedMean w (fun i => orthogonalMatrix (B i))))
    (L R : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) :
    weightedOrthogonalCenter w (fun i => L * B i * R) = L * weightedOrthogonalCenter w B * R := by
  have hm : Matrix.weightedMean w (fun i => orthogonalMatrix (L * B i * R)) =
      orthogonalMatrix L * Matrix.weightedMean w (fun i => orthogonalMatrix (B i)) *
        orthogonalMatrix R := by
    simp only [Matrix.weightedMean, orthogonalMatrix_mul, Finset.mul_sum,
      Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hu : IsUnit (Matrix.weightedMean w (fun i => orthogonalMatrix (L * B i * R))) := by
    rw [hm]
    exact ((Unitary.isUnit_coe (U := Matrix.orthogonalLinearIsometryEquiv.symm L)).mul hM).mul
      (Unitary.isUnit_coe (U := Matrix.orthogonalLinearIsometryEquiv.symm R))
  apply Matrix.orthogonalLinearIsometryEquiv.symm.injective
  apply Subtype.ext
  change orthogonalMatrix _ = orthogonalMatrix _
  rw [orthogonalMatrix_weightedOrthogonalCenter w _ hu]
  simp only [orthogonalMatrix_mul]
  rw [orthogonalMatrix_weightedOrthogonalCenter w B hM]
  exact Matrix.weightedPolarCenter_orthogonal_mul_mul_orthogonal w
    (fun i => orthogonalMatrix (B i)) (orthogonalMatrix_mem L) (orthogonalMatrix_mem R)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Smooth varying weights and smooth isometry samples give a smooth center
where their actual matrix mean is invertible. -/
theorem contMDiffAt_weightedOrthogonalCenter {w : ι → M → ℝ}
    {B : ι → M → EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n} {x : M}
    (hw : ∀ i, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (w i) x)
    (hB : ∀ i, ContMDiffAt I
      𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n))
      ∞ (B i) x)
    (hM : IsUnit (Matrix.weightedMean (fun i => w i x) (fun i => orthogonalMatrix (B i x)))) :
    ContMDiffAt I
      𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n))
      ∞ (fun y => weightedOrthogonalCenter (fun i => w i y) (fun i => B i y)) x := by
  apply (Matrix.contMDiffAt_polarIsometry hM).comp x
  exact ContMDiffAt.sum fun i _ => (hw i).smul
    ((contMDiff_orthogonalMatrix (n := n)).contMDiffAt.comp x (hB i))

end LinearIsometryEquiv
