/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract

/-! # Constant solutions in the actual heat interface -/
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A spatial and temporal constant is an actual heat solution for every smooth
metric family, on any closed slab, with no compactness or mass assumption. -/
theorem isHeatSolution_const (g : ℝ → SmoothRiemannianMetric I M) (a b c : ℝ) :
    IsHeatSolution g a b (fun _ => c) (fun _ _ => c) := by
  refine ⟨continuousOn_const, fun _ _ => contMDiff_const, ?_, fun _ => rfl⟩
  intro t ht x
  simpa only [sliceLaplacian, laplacian_const] using hasDerivAt_const t c

end RicciFlow.Analysis.Heat.Evolving
