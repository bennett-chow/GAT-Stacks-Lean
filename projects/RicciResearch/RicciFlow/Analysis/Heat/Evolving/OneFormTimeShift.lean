/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.OneFormSolution

/-! Translating the time coordinate of an actual classical one-form heat
solution, including its joint smoothness on the closed interval. -/

noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Bundle

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- Time translation preserves the actual one-form heat equation, while
translating the metric family and both endpoints by the same amount. -/
theorem IsOneFormHeatSolution.translate
    {g : ℝ → SmoothRiemannianMetric I M} {s t : ℝ}
    {alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (ha : IsOneFormHeatSolution g s t alpha) (c : ℝ) :
    IsOneFormHeatSolution (fun r => g (r - c)) (s + c) (t + c)
      (fun r => alpha (r - c)) := by
  constructor
  · apply ha.smooth.comp
      ((contMDiffOn_fst.sub contMDiffOn_const).prodMk contMDiffOn_snd)
    intro z hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  · intro r hr x v
    have hd := (ha.equation (r - c) ⟨by linarith [hr.1], by linarith [hr.2]⟩ x v).comp
      r ((hasDerivAt_id r).sub_const c)
    simpa only [Function.comp_def, id_eq, mul_one] using! hd

end RicciFlow.Analysis.Heat.Evolving
