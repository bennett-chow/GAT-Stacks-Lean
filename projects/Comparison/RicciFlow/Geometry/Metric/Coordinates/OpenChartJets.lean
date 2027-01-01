/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.ChartBridge
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OpenChartTimeJets

/-! # Original coordinate metric jets under open restriction

The equality holds as an open-chart germ, hence at every finite derivative order.
It never requires extending a metric defined on an open submanifold.
-/

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.Tensor.Coordinates ChartedSpace IsManifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- Every original coordinate Gram derivative of an ambient reference metric
agrees with its open restriction on the restricted chart target. -/
theorem iteratedFDeriv_chartGramPi_restrictOpen
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : TopologicalSpace.Opens M)
    (α : U) {y : E} (hy : y ∈ (chartAt E α).target) (j : ℕ) :
    iteratedFDeriv ℝ j (chartGramPi (g.restrictOpen U) α) y =
      iteratedFDeriv ℝ j (chartGramPi g (α : M)) y := by
  have hEq : chartGramPi (g.restrictOpen U) α =ᶠ[𝓝 y] chartGramPi g (α : M) := by
    filter_upwards [(chartAt E α).open_target.mem_nhds hy] with z hz
    funext i k
    exact chartGramOnE_restrictOpen_on_target g U α (by simpa using hz) i k
  exact (hEq.iteratedFDeriv ℝ j).self_of_nhds

end DifferentialGeometry.Geometry.Metric
