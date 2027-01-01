/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.TraceAlgebra
import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.Model

/-!
# Intrinsic Ricci trace Cauchy-Schwarz in the actual model dimension
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open scoped Topology Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Intrinsic Ricci trace estimate in the actual model dimension. -/
theorem scalar_sq_div_finrank_le_ricciNormSq [NeZero (Module.finrank ℝ E)]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M) :
    (1 / (Module.finrank ℝ E : ℝ)) * S.scalar t x ^ 2 ≤
      normSq0S (S.family.metric t) x 2 (S.ricci t x) := by
  classical
  let : Nonempty (CoordinateIdx (𝕜 := ℝ) E) :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
  let basis := coordinateFrameAtToBasis (I := I) x
  let gInv := fun k l => inverseMetricFlatModelInChartComponent
    (I := I) (S.family.metric t) x k l (extChartAt I x x)
  have hinv : MetricInverseInBasis (I := I) (S.family.metric t) x basis gInv :=
    inverseMetricFlatModelInChart_metricInverseInBasis_center (I := I) (S.family.metric t) x
  have h := metricTracePair0SAt_sq_div_rank_le_normSq0S
    (I := I) (S.family.metric t) basis gInv hinv (S.ricci t x)
  rw [SolutionOn.scalar_eq_metricTrace]
  simpa only [CoordinateIdx, Fintype.card_fin, SolutionOn.family_metric, SolutionOn.ricci,
    SolutionFamily.ricci_apply, SolutionOn.ricciAt] using h

end DifferentialGeometry.PDE.RicciFlow
