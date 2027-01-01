/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ReversedHamiltonGeometry

/-! # Exact actual volume rate in reversed Ricci time -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Reversal changes the forward volume rate -R to the actual backward rate R. -/
theorem reversed_ricci_volume_rate
    (g : ℝ → SmoothRiemannianMetric I M) {a b s : ℝ}
    (hflow : IsRicciFlowOn g (Icc a b)) (hs : s ∈ Ioo 0 (b - a)) (x : M) :
    (1 / 2) * traceTimeDerivMetric I (fun r => g (b - r)) s x =
      metricScalarAt (g (b - s)) x := by
  have ht : b - s ∈ Ioo a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [traceTimeDerivMetric_reflect,
    traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g
      (fun y v w => (hflow.equation (b - s) ⟨ht.1.le, ht.2.le⟩ y v w).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)) x]
  ring

end RicciFlow.Geometry.Flow
