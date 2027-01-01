/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.EndpointRestrictionOn
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import DifferentialGeometry.Geometry.Curvature.RicciRestriction

/-! # The original Ricci flow on an open spatial subset -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Open spatial restriction preserves the actual original metric extensions and
Ricci equation on the same time carrier, including its admitted endpoints. -/
theorem IsRicciFlowOn.restrictOpen
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : IsRicciFlowOn g J) (U : TopologicalSpace.Opens M) :
    IsRicciFlowOn (fun t => (g t).restrictOpen U) J := by
  constructor
  · exact hg.metric_local_extension.restrictOpen_timeSet U
  · intro t ht x v w
    simpa only [SmoothRiemannianMetric.restrictOpen_inner,
      DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen,
      mfderiv_subtype_val_apply] using hg.equation t ht (x : M) v w
end RicciFlow.Geometry.Flow
