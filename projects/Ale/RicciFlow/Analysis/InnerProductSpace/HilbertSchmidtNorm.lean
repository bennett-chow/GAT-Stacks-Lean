/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.InnerProductSpace.HilbertSchmidt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! # Explicit Hilbert–Schmidt norms

The Hilbert–Schmidt norm is named explicitly. The norm instance on continuous
linear maps remains the operator norm for the given inner products.
-/

noncomputable section
namespace ContinuousLinearMap

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The Hilbert–Schmidt norm for the specified inner products. -/
def hilbertSchmidtNorm (A : E →L[ℝ] F) : ℝ :=
  Real.sqrt (A.hilbertSchmidtInner A)

theorem hilbertSchmidtNorm_eq_norm {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] F) :
    A.hilbertSchmidtNorm = ‖b.continuousLinearMapEquiv A‖ := by
  rw [hilbertSchmidtNorm, hilbertSchmidtInner_eq_inner b, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

theorem hilbertSchmidtNorm_nonneg (A : E →L[ℝ] F) : 0 ≤ A.hilbertSchmidtNorm :=
  Real.sqrt_nonneg _

theorem hilbertSchmidtNorm_sq_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] F) :
    A.hilbertSchmidtNorm ^ 2 = ∑ i, ‖A (b i)‖ ^ 2 := by
  rw [hilbertSchmidtNorm, hilbertSchmidtInner_eq_sum b]
  simp_rw [real_inner_self_eq_norm_sq]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem hilbertSchmidtNorm_add_le (A B : E →L[ℝ] F) :
    (A + B).hilbertSchmidtNorm ≤ A.hilbertSchmidtNorm + B.hilbertSchmidtNorm := by
  simp_rw [hilbertSchmidtNorm_eq_norm (stdOrthonormalBasis ℝ E)]
  rw [map_add]
  exact norm_add_le _ _

/-- Postcomposition costs only the operator norm of the output map. -/
theorem hilbertSchmidtNorm_comp_le (B : F →L[ℝ] G) (A : E →L[ℝ] F) :
    (B.comp A).hilbertSchmidtNorm ≤ ‖B‖ * A.hilbertSchmidtNorm := by
  apply (sq_le_sq₀ (hilbertSchmidtNorm_nonneg _)
    (mul_nonneg (norm_nonneg _) (hilbertSchmidtNorm_nonneg _))).mp
  rw [mul_pow, hilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℝ E),
    hilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℝ E), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [comp_apply, mul_pow] using
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (B.le_opNorm (A _))

variable [FiniteDimensional ℝ F]

/-- Taking the adjoint preserves the Hilbert–Schmidt norm. -/
theorem hilbertSchmidtNorm_adjoint (A : E →L[ℝ] F) :
    A.adjoint.hilbertSchmidtNorm = A.hilbertSchmidtNorm := by
  apply (sq_eq_sq₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _)).mp
  rw [hilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℝ F),
    hilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℝ E)]
  simp_rw [← (stdOrthonormalBasis ℝ E).sum_sq_inner_right (A.adjoint _),
    A.adjoint_inner_right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ =>
    (stdOrthonormalBasis ℝ F).sum_sq_inner_left _

variable [FiniteDimensional ℝ G]

/-- Precomposition costs only the operator norm of the input map. -/
theorem hilbertSchmidtNorm_comp_le_right (B : F →L[ℝ] G) (A : E →L[ℝ] F) :
    (B.comp A).hilbertSchmidtNorm ≤ B.hilbertSchmidtNorm * ‖A‖ := by
  rw [← hilbertSchmidtNorm_adjoint, adjoint_comp]
  calc
    (A.adjoint.comp B.adjoint).hilbertSchmidtNorm ≤
        ‖A.adjoint‖ * B.adjoint.hilbertSchmidtNorm := hilbertSchmidtNorm_comp_le _ _
    _ = B.hilbertSchmidtNorm * ‖A‖ := by
      rw [hilbertSchmidtNorm_adjoint, ContinuousLinearMap.adjoint.norm_map, mul_comm]

end ContinuousLinearMap
