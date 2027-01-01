/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CovariantCoreL2
import RicciFlow.Geometry.Manifold.ZeroDimensionalCovectors
import DifferentialGeometry.Analysis.Integration.L2.Hilbert.DenseSubset

/-! The geometric L² covector space vanishes in dimension zero. -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Integral.L2
open RicciFlow.Geometry.Operator RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [SigmaCompactSpace M]

/-- Every L² covector is zero when the model space has dimension zero.
The conclusion concerns the actual completion of the geometric smooth core. -/
theorem covectorL2_eq_zero_of_finrank_eq_zero (g : SmoothRiemannianMetric I M)
    (h : Module.finrank ℝ E = 0) (u : TensorL2 0 1 g) : u = 0 := by
  refine SmoothCcTensor.denseRange_toL2.induction_on u ?_ ?_
  · exact isClosed_eq continuous_id continuous_const
  · intro S
    have hS : S = 0 := (compactTensorToCovariantEquiv g 1).injective (by
      rw [map_zero]
      exact covectorField_eq_zero_of_finrank_eq_zero h _)
    rw [hS, map_zero]

end RicciFlow.Analysis.Sobolev
