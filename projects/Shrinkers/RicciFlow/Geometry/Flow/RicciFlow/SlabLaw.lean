/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.RicciFlow
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel

/-! # The original interval Ricci law supplies the regular-chart slab law

The same metric coefficients and within-domain Ricci equation are retained.
Only order-connectedness is used to admit every closed slab between its endpoints.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The original coefficient extensions yield the existing regular-chart Ricci law,
with no new flow, kernel, curvature, compactness or dimension premise. -/
theorem IsRicciFlowOn.toSlabRicciFlow
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (h : IsRicciFlowOn g J) (hJ : OrdConnected J) :
    RicciFlow.Geometry.IsRicciFlowOn g J where
  locallySmooth c hc d hd _ :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn (a := c) (b := d)
      h.metric_local_extension (hJ.out hc hd)
  equation := h.equation

end RicciFlow.Geometry.Flow
