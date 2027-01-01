/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.OneFormSolution

/-! Restricting an actual classical one-form heat solution to a smaller
closed interval and resetting its initial time to zero. -/

noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Bundle

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- Restrict the actual one-form equation and joint smoothness to a closed
subinterval without changing the time coordinate or the metric path. -/
theorem IsOneFormHeatSolution.restrict
    {g : ℝ → SmoothRiemannianMetric I M} {s t a b : ℝ}
    {alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (ha : IsOneFormHeatSolution g s t alpha) (hsa : s ≤ a) (hbt : b ≤ t) :
    IsOneFormHeatSolution g a b alpha := by
  refine ⟨ha.smooth.mono ?_, ?_⟩
  · intro z hz
    exact ⟨⟨hsa.trans hz.1.1, hz.1.2.trans hbt⟩, hz.2⟩
  · intro r hr
    exact ha.equation r ⟨hsa.trans_lt hr.1, hr.2.trans_le hbt⟩

/-- Restrict and translate the actual equation and joint smoothness to
any closed subinterval, with the same geometric one-form values. -/
theorem IsOneFormHeatSolution.slice
    {g : ℝ → SmoothRiemannianMetric I M} {s t c d : ℝ}
    {alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (ha : IsOneFormHeatSolution g s t alpha) (hc : s ≤ c) (hd : d ≤ t) :
    IsOneFormHeatSolution (fun r => g (c + r)) 0 (d - c) (fun r => alpha (c + r)) := by
  constructor
  · apply ha.smooth.comp
      ((contMDiffOn_const.add contMDiffOn_fst).prodMk contMDiffOn_snd)
    intro z hz
    refine ⟨?_, hz.2⟩
    change s ≤ c + z.1 ∧ c + z.1 ≤ t
    constructor <;> linarith [hz.1.1, hz.1.2]
  · intro r hr x v
    have h := (ha.equation (c + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩ x v).comp
      r ((hasDerivAt_id r).const_add c)
    simpa only [Function.comp_def, id_eq, mul_one] using! h

end RicciFlow.Analysis.Heat.Evolving
