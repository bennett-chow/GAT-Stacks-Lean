/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.OneParameter
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport

/-! # Smoothness of actual Lie-group one-parameter subgroups

The smooth-flow theorem is applied to the completeness proved in `OneParameter`.
No compact-support assumption is used.
-/

noncomputable section
open Function Manifold DifferentialGeometry.Analysis.ODE
open scoped Manifold ContDiff

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]

/-- The constructed one-parameter subgroup is smooth at every real time. -/
theorem contMDiff_oneParameterCurve (v : GroupLieAlgebra I G) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (oneParameterCurve v) := by
  let hc := exists_isMIntegralCurve_mulInvariantVectorField (I := I) v
  have h := contMDiff_curveAt (mulInvariantVectorField v)
    (contMDiff_mulInvariantVectorField_smooth v) hc
  have heq : curveAt (mulInvariantVectorField v) hc (1 : G) = oneParameterCurve v :=
    eq_oneParameterCurve (curveAt_integralCurve _ hc 1) (curveAt_zero _ hc 1)
  simpa only [Function.comp_def, heq, id_eq] using
    h.comp (contMDiff_id.prodMk (contMDiff_const (c := (1 : G))))

end LieGroup
