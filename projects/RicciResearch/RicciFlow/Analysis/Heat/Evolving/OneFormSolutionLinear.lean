/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.OneFormSolution
import RicciFlow.Geometry.Operator.CovariantLaplacianLinear
import DifferentialGeometry.Bundle.Section

/-! Linear operations preserve the actual smooth one-form heat equation. -/

noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Bundle

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- Addition of classical one-form heat solutions preserves the equation
and joint smoothness on the entire closed interval. -/
theorem IsOneFormHeatSolution.add
    {g : ℝ → SmoothRiemannianMetric I M} {s t : ℝ}
    {alpha beta : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (ha : IsOneFormHeatSolution g s t alpha) (hb : IsOneFormHeatSolution g s t beta) :
    IsOneFormHeatSolution g s t (fun r => alpha r + beta r) := by
  refine ⟨ha.smooth.add_bundle hb.smooth, ?_⟩
  intro r hr x v
  convert (ha.equation r hr x v).add (hb.equation r hr x v) using 1
  · rfl
  · rw [roughLap0SField_add]
    simp only [ContMDiffSection.coe_add, Pi.add_apply, Tensor0SSpace.add_apply,
      Tensor0SSpace.sub_apply, covariantEndomorphismAction0S_apply, Fin.sum_univ_one]
    ring

/-- Constant scaling of a classical one-form heat solution preserves its
actual equation and closed-interval joint regularity. -/
theorem IsOneFormHeatSolution.smul
    {g : ℝ → SmoothRiemannianMetric I M} {s t : ℝ}
    {alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (ha : IsOneFormHeatSolution g s t alpha) (c : ℝ) :
    IsOneFormHeatSolution g s t (fun r => c • alpha r) := by
  refine ⟨contMDiffOn_const.smul_bundle ha.smooth, ?_⟩
  intro r hr x v
  convert (ha.equation r hr x v).const_mul c using 1
  · rfl
  · rw [roughLap0SField_smul]
    simp only [ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.smul_apply,
      Tensor0SSpace.sub_apply, covariantEndomorphismAction0S_apply, Fin.sum_univ_one,
      smul_eq_mul]
    ring

end RicciFlow.Analysis.Heat.Evolving
