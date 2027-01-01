import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Operator.Basic

/-! The ordinary finite-dimensional complex trace is bounded in its original operator norm. -/
noncomputable section
namespace ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- The unchanged ordinary complex trace has the dimension times operator norm bound. -/
theorem norm_trace_le_finrank_mul_norm (A : E →L[ℂ] E) :
    ‖LinearMap.trace ℂ E A.toLinearMap‖ ≤ (Module.finrank ℂ E : ℝ) * ‖A‖ := by
  classical
  let b := stdOrthonormalBasis ℂ E
  rw [LinearMap.trace_eq_sum_inner A.toLinearMap b]
  calc
    _ ≤ ∑ j, ‖inner ℂ (b j) (A (b j))‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin (Module.finrank ℂ E), ‖A‖ := by
      apply Finset.sum_le_sum
      intro j _
      have h := (norm_inner_le_norm (𝕜 := ℂ) (b j) (A (b j))).trans
        (mul_le_mul_of_nonneg_left (A.le_opNorm (b j)) (norm_nonneg (b j)))
      simpa only [b.orthonormal.norm_eq_one, mul_one, one_mul] using h
    _ = _ := by simp

/-- The trace difference is controlled by the norm of the original operator difference. -/
theorem norm_trace_sub_le_finrank_mul_norm (A B : E →L[ℂ] E) :
    ‖LinearMap.trace ℂ E A.toLinearMap - LinearMap.trace ℂ E B.toLinearMap‖ ≤
      (Module.finrank ℂ E : ℝ) * ‖A - B‖ := by
  have h := norm_trace_le_finrank_mul_norm (A - B)
  change ‖LinearMap.trace ℂ E (A.toLinearMap - B.toLinearMap)‖ ≤ _ at h
  simpa only [map_sub] using h
end ContinuousLinearMap
