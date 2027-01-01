/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.WeightedCenter
import RicciFlow.Analysis.Matrix.PolarAdjoint

/-! # Agreement of frame and coframe polar-center conventions

The pinned frame bundle stores coframes. The inverse of its weighted center is
exactly the polar center formed from the original frames, not a different
averaging construction. The bridge uses the actual transpose identity.
-/

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace LinearIsometryEquiv
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

@[simp]
theorem orthogonalMatrix_symm (U : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) :
    orthogonalMatrix U.symm = (orthogonalMatrix U)ᵀ := by
  rw [← inv_def, orthogonalMatrix, map_inv]
  rfl

/-- Inverting every sample inverts the canonical orthogonal center. -/
theorem weightedOrthogonalCenter_symm (w : ι → ℝ)
    (B : ι → EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
    (hM : IsUnit (Matrix.weightedMean w (fun i => orthogonalMatrix (B i)))) :
    weightedOrthogonalCenter w (fun i => (B i).symm) = (weightedOrthogonalCenter w B).symm := by
  have he : Matrix.weightedMean w (fun i => orthogonalMatrix (B i).symm) =
      (Matrix.weightedMean w (fun i => orthogonalMatrix (B i)))ᵀ := by
    simp only [Matrix.weightedMean, orthogonalMatrix_symm, Matrix.transpose_sum,
      Matrix.transpose_smul]
  have hu : IsUnit (Matrix.weightedMean w (fun i => orthogonalMatrix (B i).symm)) := by
    rw [he, Matrix.isUnit_transpose]
    exact hM
  apply Matrix.orthogonalLinearIsometryEquiv.symm.injective
  apply Subtype.ext
  change orthogonalMatrix _ = orthogonalMatrix _
  rw [orthogonalMatrix_weightedOrthogonalCenter w _ hu, orthogonalMatrix_symm,
    orthogonalMatrix_weightedOrthogonalCenter w _ hM]
  simp only [orthogonalMatrix_symm]
  exact Matrix.weightedPolarCenter_transpose w _ hM

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Weighted frame center represented through the existing coframe construction. -/
def weightedFrameCenter (q : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] V) (w : ι → ℝ)
    (B : ι → EuclideanSpace ℝ n ≃ₗᵢ[ℝ] V) : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] V :=
  (weightedCoframeCenter q.symm w (fun i => (B i).symm)).symm

/-- The inverse-coframe convention gives precisely the center of the original
frames in orthonormal coordinates, followed by the reference frame. -/
theorem weightedFrameCenter_eq (q : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] V) (w : ι → ℝ)
    (B : ι → EuclideanSpace ℝ n ≃ₗᵢ[ℝ] V)
    (hM : IsUnit (Matrix.weightedMean w (fun i => orthogonalMatrix ((B i).trans q.symm)))) :
    weightedFrameCenter q w B =
      (weightedOrthogonalCenter w (fun i => (B i).trans q.symm)).trans q := by
  unfold weightedFrameCenter weightedCoframeCenter
  simp only [symm_symm, symm_trans]
  have he : (fun i => q.trans (B i).symm) =
      (fun i => ((B i).trans q.symm).symm) := by
    simp only [symm_trans, symm_symm]
  rw [he, weightedOrthogonalCenter_symm w _ hM, symm_symm]

end LinearIsometryEquiv
