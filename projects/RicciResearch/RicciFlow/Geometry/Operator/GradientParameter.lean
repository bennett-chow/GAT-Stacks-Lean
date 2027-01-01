/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Family.Stationary
import DifferentialGeometry.Geometry.Metric.Family.Regularity.Gradient
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient

/-! Joint smoothness of the target gradient for a smooth real-parameter family. -/

noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Taking the target gradient preserves joint smoothness in a real parameter
and the target point. The metric is fixed. -/
theorem contMDiff_gradient_real_parameter (g : SmoothRiemannianMetric I M)
    (f : ℝ × M → ℝ) (hf : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (TotalSpace.mk' E p.2
        (gradFun g (fun y => f (p.1, y)) p.2) : TangentBundle I M)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hm := metricFamilySmoothOn_stationary g (RealTimeInterval.univ 0)
  have hh := hm.gradient_joint_contMDiffOn hf.contMDiffOn
  simpa only [RealTimeInterval.univ, univ_prod_univ, contMDiffOn_univ,
    stationaryMetricFamily, DifferentialGeometry.Geometry.Connection.gradient_eq_gradFun] using hh

end RicciFlow.Geometry.Operator
