/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume
import RicciFlow.Geometry.Metric.Family.EndpointRegularity

/-!
# Closed-band chart Gram regularity

Local smooth coefficient extensions give joint continuity of the actual chart
Gram coefficients on the same closed band. No off-band regularity is required.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Local smoothness of the actual metric family on a closed band gives
continuity of every chart Gram coefficient on that same band. -/
theorem bandChartGram_of_locallySmoothOn
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b)) :
    BandChartGram g a b := by
  intro α i j
  exact (DifferentialGeometry.Geometry.Curvature.chartGramMatrix_joint_contMDiffOn
    g (Icc a b) hg.contMDiffOn α i j).continuousOn

end RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume
