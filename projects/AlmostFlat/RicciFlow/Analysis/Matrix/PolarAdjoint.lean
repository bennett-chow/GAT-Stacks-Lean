/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.WeightedPolarCenter

/-! # Transpose compatibility of the canonical polar factor

This identifies polar centers formed from orthonormal frames with those formed
from their inverse coframes. Invertibility is retained explicitly.
-/

noncomputable section
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace Matrix
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- Positive definite matrices have identity polar factor. -/
theorem PosDef.polarFactor_eq_one {P : Matrix n n ℝ} (hP : P.PosDef) :
    polarFactor P = 1 := by
  have hs : CFC.sqrt (Pᴴ * P) = P := by
    apply CFC.sqrt_unique _ hP.posSemidef.nonneg
    rw [hP.isHermitian.eq]
  rw [polarFactor, hs]
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hP.isUnit)

/-- Polar correction commutes with transpose on invertible real matrices. -/
theorem polarFactor_transpose {A : Matrix n n ℝ} (hA : IsUnit A) :
    polarFactor Aᵀ = (polarFactor A)ᵀ := by
  let P := CFC.sqrt (Aᴴ * A)
  have hP : P.PosDef := isStrictlyPositive_iff_posDef.mp
    (IsStrictlyPositive.sqrt _
      (PosDef.conjTranspose_mul_self A (mulVec_injective_of_isUnit hA)).isStrictlyPositive)
  have hPt : Pᵀ = P := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  have he : Aᵀ = P * (polarFactor A)ᵀ := by
    calc
      Aᵀ = (polarFactor A * P)ᵀ := congrArg transpose (polarFactor_mul_sqrt hA).symm
      _ = P * (polarFactor A)ᵀ := by rw [transpose_mul, hPt]
  have hU : (polarFactor A)ᵀ ∈ orthogonalGroup n ℝ := by
    apply (mem_orthogonalGroup_iff' n ℝ).mpr
    simpa only [transpose_transpose] using
      (mem_orthogonalGroup_iff n ℝ).mp (polarFactor_mem_orthogonalGroup hA)
  rw [he, polarFactor_mul_orthogonal _ hU, hP.polarFactor_eq_one, one_mul]

/-- Weighted polar centers of inverse orthogonal frames are inverse centers;
this matrix identity applies more generally to any invertible weighted mean. -/
theorem weightedPolarCenter_transpose (w : ι → ℝ) (B : ι → Matrix n n ℝ)
    (hM : IsUnit (weightedMean w B)) :
    weightedPolarCenter w (fun i => (B i)ᵀ) = (weightedPolarCenter w B)ᵀ := by
  have he : weightedMean w (fun i => (B i)ᵀ) = (weightedMean w B)ᵀ := by
    simp only [weightedMean, transpose_sum, transpose_smul]
  unfold weightedPolarCenter
  rw [he, polarFactor_transpose hM]

end Matrix
