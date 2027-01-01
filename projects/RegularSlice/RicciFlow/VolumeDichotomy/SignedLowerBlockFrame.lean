/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedLowerBlockInvariant
import RicciFlow.VolumeDichotomy.RankOneCoordinates

/-! # Independence of the horizontal frame for the regularized lower gap -/

noncomputable section
open scoped Matrix
namespace RicciFlow.VolumeDichotomy

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

private theorem conjugate_product (U A B : Mat) (h : Uᵀ * U = 1) :
    (U * A * Uᵀ) * (U * B * Uᵀ) = U * (A * B) * Uᵀ := by
  calc
    _ = U * A * (Uᵀ * U) * B * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- Changing orthonormal coordinates conjugates the entire lower block,
including its trace correction. This also permits orientation reversal. -/
theorem traceFreeLowerBlock_conjugate (U A : Mat) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) :
    traceFreeLowerBlock (U * A * Uᵀ) = U * traceFreeLowerBlock A * Uᵀ := by
  let P := lowerPlaneProjection A
  have hp : lowerPlaneProjection (U * A * Uᵀ) = U * P * Uᵀ := by
    simp only [P, lowerPlaneProjection, topLineProjection_conjugate U A hU hU', Matrix.mul_sub,
      Matrix.mul_one, Matrix.sub_mul, hU']
  have hb : lowerPlaneProjection (U * A * Uᵀ) * (U * A * Uᵀ) *
      lowerPlaneProjection (U * A * Uᵀ) = U * (P * A * P) * Uᵀ := by
    rw [hp, conjugate_product U P A hU, conjugate_product U (P*A) P hU]
  have ht : Matrix.trace (U * (P*A*P) * Uᵀ) = Matrix.trace (P*A*P) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  unfold traceFreeLowerBlock
  dsimp only
  rw [hb, ht, hp]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, P]

/-- The regularized scalar is unchanged by any orthogonal change of coordinates,
including a varying frame evaluated pointwise and a double lower eigenvalue. -/
theorem regularizedLowerBlockGap_conjugate (U A : Mat) (ε : ℝ)
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) :
    regularizedLowerBlockGap ε (U * A * Uᵀ) = regularizedLowerBlockGap ε A := by
  simp only [regularizedLowerBlockGap, lowerBlockSquaredGap,
    traceFreeLowerBlock_conjugate U A hU hU', trace_square_conjugation _ U Uᵀ hU]

/-- If an orthonormal principal frame has entries (w,u,z), the scalar computed
in the original frame equals the regularized gap between its lower eigenvalues. -/
theorem regularizedLowerBlockGap_of_principal_frame (A U : Mat) (ε : ℝ) {w u z : ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hdiag : U * A * Uᵀ = Matrix.diagonal ![w, u, z]) (hu : u < w) (hz : z < w) :
    regularizedLowerBlockGap ε A = Real.sqrt ((z-u)^2 + ε^2) := by
  rw [← regularizedLowerBlockGap_conjugate U A ε hU hU', hdiag]
  unfold regularizedLowerBlockGap
  rw [lowerBlockSquaredGap_diagonal_of_lt hu hz]

end RicciFlow.VolumeDichotomy
