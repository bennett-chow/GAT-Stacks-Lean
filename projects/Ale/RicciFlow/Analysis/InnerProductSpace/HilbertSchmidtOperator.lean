/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.InnerProductSpace.BilinearHilbertSchmidt

/-! # Operator bounds from explicit Hilbert–Schmidt norms

The original operator-norm instances are retained. The bilinear estimate uses
the full ordered coefficient norm, with no alternating-tensor normalization.
-/

noncomputable section
namespace ContinuousLinearMap

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

theorem hilbertSchmidtNorm_toSpanSingleton (v : E) :
    (toSpanSingleton ℝ v).hilbertSchmidtNorm = ‖v‖ := by
  apply (sq_eq_sq₀ (hilbertSchmidtNorm_nonneg _) (norm_nonneg _)).mp
  rw [hilbertSchmidtNorm_sq_eq_sum (OrthonormalBasis.singleton Unit ℝ)]
  simp

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

theorem norm_le_hilbertSchmidtNorm (A : E →L[ℝ] F) :
    ‖A‖ ≤ A.hilbertSchmidtNorm := by
  apply A.opNorm_le_bound (hilbertSchmidtNorm_nonneg _)
  intro v
  have h := hilbertSchmidtNorm_comp_le_right A (toSpanSingleton ℝ v)
  have heq : A.comp (toSpanSingleton ℝ v) = toSpanSingleton ℝ (A v) := by
    apply ContinuousLinearMap.ext
    intro t
    simp
  simpa only [heq, hilbertSchmidtNorm_toSpanSingleton, norm_toSpanSingleton] using h

/-- The ordinary bilinear operator norm is bounded by the ordered
Hilbert–Schmidt norm for the same three inner products. -/
theorem norm_le_bilinearHilbertSchmidtNorm (B : E →L[ℝ] F →L[ℝ] G) :
    ‖B‖ ≤ B.bilinearHilbertSchmidtNorm := by
  let L := ((stdOrthonormalBasis ℝ F).continuousLinearMapEquiv.toContinuousLinearMap).comp B
  apply B.opNorm_le_bound (bilinearHilbertSchmidtNorm_nonneg _)
  intro v
  calc
    ‖B v‖ ≤ (B v).hilbertSchmidtNorm := norm_le_hilbertSchmidtNorm _
    _ = ‖L v‖ := hilbertSchmidtNorm_eq_norm (stdOrthonormalBasis ℝ F) _
    _ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
    _ ≤ L.hilbertSchmidtNorm * ‖v‖ :=
      mul_le_mul_of_nonneg_right (norm_le_hilbertSchmidtNorm L) (norm_nonneg _)
    _ = B.bilinearHilbertSchmidtNorm * ‖v‖ := rfl

end ContinuousLinearMap
