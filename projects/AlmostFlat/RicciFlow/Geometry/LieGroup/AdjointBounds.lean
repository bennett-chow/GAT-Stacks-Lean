/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.TangentBracket
import RicciFlow.Analysis.NormedAlgebra.ExponentialNorm

/-! # Quantitative bounds for the actual adjoint of an exponential

All norms are the existing model and operator norms. The proof uses the actual
adjoint-exponential identity, so these bounds apply to the constructed group
exponential without a matrix-group realization.
-/

noncomputable section
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- Actual adjoint deviation controlled by the canonical tangent bracket. -/
theorem norm_adjoint_exp_sub_id_le (x : E) :
    ‖(show E →L[ℝ] E from adjointContinuous (I := I) (exp (I := I) (G := G) x)) -
      ContinuousLinearMap.id ℝ E‖ ≤
        Real.exp (‖tangentBracket (I := I) (G := G)‖ * ‖x‖) - 1 := by
  have he : tangentAdjoint (I := I) (G := G) x =
      tangentBracket (I := I) (G := G) x := by ext y; rfl
  have hb : ‖tangentAdjoint (I := I) (G := G) x‖ ≤
      ‖tangentBracket (I := I) (G := G)‖ * ‖x‖ := by
    rw [he]
    exact (tangentBracket (I := I) (G := G)).le_opNorm x
  have hn := congrArg (fun T : E →L[ℝ] E => ‖T - ContinuousLinearMap.id ℝ E‖)
    (adjoint_exp (I := I) (G := G) x)
  exact hn.trans_le ((NormedSpace.norm_exp_sub_one_le_exp_norm_sub_one
    (tangentAdjoint (I := I) (G := G) x)).trans
    (sub_le_sub_right (Real.exp_le_exp.mpr hb) 1))

/-- Actual adjoint growth controlled by the canonical tangent bracket. -/
theorem norm_adjoint_exp_le (x : E) :
    ‖(show E →L[ℝ] E from adjointContinuous (I := I) (exp (I := I) (G := G) x))‖ ≤
      Real.exp (‖tangentBracket (I := I) (G := G)‖ * ‖x‖) := by
  have h := norm_le_norm_sub_add
    (show E →L[ℝ] E from adjointContinuous (I := I) (exp (I := I) (G := G) x))
    (ContinuousLinearMap.id ℝ E)
  have hd := norm_adjoint_exp_sub_id_le (I := I) (G := G) x
  have hi := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
  linarith

end LieGroup
