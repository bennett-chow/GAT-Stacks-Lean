/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.AdjointExponential

/-! # The canonical tangent bracket in the existing model norm

Finite dimensionality bundles the canonical tangent Lie bracket as a continuous
bilinear map for the given model norm. No replacement norm or inner product is
introduced. Its operator norm gives the bilinear estimate needed for local
Maurer–Cartan development and defect estimates.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace LieGroup
attribute [local instance] LieRing.ofAssociativeRing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- The actual tangent bracket, continuously bundled in the given model norm. -/
def tangentBracket : E →L[ℝ] E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (show E →ₗ[ℝ] E →ₗ[ℝ] E from (LieAlgebra.ad ℝ (GroupLieAlgebra I G)).toLinearMap))

@[simp] theorem tangentBracket_apply (v w : GroupLieAlgebra I G) :
    tangentBracket (I := I) (G := G) v w = (show E from (⁅v, w⁆ : GroupLieAlgebra I G)) := rfl

/-- A genuine finite bilinear bound for the actual bracket, in the model norm. -/
theorem norm_lie_le_tangentBracket (v w : GroupLieAlgebra I G) :
    ‖(show E from (⁅v, w⁆ : GroupLieAlgebra I G))‖ ≤
      ‖tangentBracket (I := I) (G := G)‖ * ‖(show E from v)‖ * ‖(show E from w)‖ := by
  exact ((tangentBracket (I := I) (G := G) v).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right ((tangentBracket (I := I) (G := G)).le_opNorm v)
      (norm_nonneg (show E from w)))

end LieGroup
