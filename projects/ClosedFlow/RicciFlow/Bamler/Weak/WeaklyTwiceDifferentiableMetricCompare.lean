/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Weak.WeaklyTwiceDifferentiableMetricIndependence
import DifferentialGeometry.Geometry.Metric.Family.Stationary
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalCarrierBounds

/-! # Two smooth metrics are comparable on compact sets

Proves `MetricCompareOnCompactStatement` from the pinned uniform comparison of a smooth metric
family with a reference metric on a compact set, applied to the stationary family.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn in
omit [SigmaCompactSpace M] in
/-- Two smooth metrics are comparable on a compact set. -/
theorem metricCompareOnCompactStatement_holds : MetricCompareOnCompactStatement I M := by
  intro g g' K hK
  obtain ⟨L, hL, hcmp⟩ :=
    metricFamily_uniform_comparison_on_compact_carrier
      (D := RealTimeInterval.closed 0 0 le_rfl) (stationaryMetricFamily g').metric
      (metricFamilySmoothOn_stationary g' _) (isCompact_singleton (x := (0 : ℝ)))
      (fun t ht => by rw [mem_singleton_iff.mp ht]; exact ⟨le_rfl, le_rfl⟩) g hK
  exact ⟨L ^ 2, by positivity, fun x hx v => (hcmp 0 rfl x hx v).2⟩

end RicciFlow.Bamler.Weak
