import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Operator.NNNorm

/-! # Transport of a joint graph-norm bound by the actual source and target equivalences -/
noncomputable section
open scoped NNReal
namespace ContinuousLinearEquiv
variable {𝕜 X Y A B A' B' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup A] [NormedSpace 𝕜 A]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup A'] [NormedSpace 𝕜 A']
  [NormedAddCommGroup B'] [NormedSpace 𝕜 B']

/-- A joint lower bound is preserved under source equivalence and isometric codomain maps. -/
theorem exists_pair_norm_bound_of_intertwining
    (U : X ≃L[𝕜] Y) (V : A ≃ₗᵢ[𝕜] A') (W : B ≃ₗᵢ[𝕜] B')
    (D : X →L[𝕜] A) (J : X →L[𝕜] B) (d : Y →L[𝕜] A') (j : Y →L[𝕜] B')
    (hD : ∀ x, d (U x) = V (D x)) (hJ : ∀ x, j (U x) = W (J x))
    (h : ∃ C : ℝ≥0, ∀ x, ‖x‖ ≤ (C : ℝ) * (‖D x‖ + ‖J x‖)) :
    ∃ C : ℝ≥0, ∀ y, ‖y‖ ≤ (C : ℝ) * (‖d y‖ + ‖j y‖) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨‖U.toContinuousLinearMap‖₊ * C, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := U.surjective y
  rw [hD, hJ, V.norm_map, W.norm_map]
  calc
    ‖U x‖ ≤ ‖U.toContinuousLinearMap‖ * ‖x‖ := U.toContinuousLinearMap.le_opNorm x
    _ ≤ ‖U.toContinuousLinearMap‖ * ((C : ℝ) * (‖D x‖ + ‖J x‖)) :=
      mul_le_mul_of_nonneg_left (hC x) U.toContinuousLinearMap.opNorm_nonneg
    _ = _ := by simp only [NNReal.coe_mul, coe_nnnorm]; ring

end ContinuousLinearEquiv
