/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.AdjointExponential
import RicciFlow.Analysis.NormedAlgebra.ExponentialIntertwining

/-! # Lie homomorphisms intertwine adjoints of one-parameter subgroups

The input is solely a homomorphism of the canonical tangent Lie algebras.
No integrating group map is assumed. The proof uses the actual Ad-exp identity
and continuous-linear intertwining of convergent operator exponentials.
-/

noncomputable section
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [LieGroup I' ∞ G'] [T2Space G'] [I'.Boundaryless]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)
private local instance : LieGroup I' (minSmoothness ℝ 3) G' :=
  LieGroup.of_le (n := ∞) (by simp)
private local instance : NormedAlgebra ℚ (E →L[ℝ] E) :=
  NormedAlgebra.restrictScalars ℚ ℝ _
private local instance : NormedAlgebra ℚ (E' →L[ℝ] E') :=
  NormedAlgebra.restrictScalars ℚ ℝ _

set_option backward.isDefEq.respectTransparency false in
/-- A tangent Lie homomorphism intertwines the actual adjoints along the
corresponding actual one-parameter subgroups, before constructing a group map. -/
theorem lieHom_adjoint_oneParameter
    (F : GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra I' G')
    (v w : GroupLieAlgebra I G) (t : ℝ) :
    F (adjointContinuous (I := I) (oneParameterCurve v t) w) =
      adjointContinuous (I := I') (oneParameterCurve (F v) t) (F w) := by
  let f : E →L[ℝ] E' := (show E →ₗ[ℝ] E' from F.toLinearMap).toContinuousLinearMap
  have hc : f.comp (t • tangentAdjoint v) = (t • tangentAdjoint (F v)).comp f := by
    ext x
    change F (t • ⁅v, (show GroupLieAlgebra I G from x)⁆) =
      t • ⁅F v, F (show GroupLieAlgebra I G from x)⁆
    rw [map_smul, F.map_lie]
  have he := congrArg (fun T : E →L[ℝ] E' => T w)
    (f.comp_exp_eq_exp_comp (t • tangentAdjoint v) (t • tangentAdjoint (F v)) hc)
  simpa only [adjoint_oneParameter_eq_exp] using! he

end LieGroup
