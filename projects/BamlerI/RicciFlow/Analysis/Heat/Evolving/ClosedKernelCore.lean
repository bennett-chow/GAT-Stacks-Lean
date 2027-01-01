/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts
import RicciFlow.Geometry.Metric.Family.EndpointRegularity
import DifferentialGeometry.Geometry.Metric.OpenEmbeddingPullback

/-! # Retained closed kernels and their actual isometric cores -/
noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} (J : ModelWithCorners ℝ F H')
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A retained closed approximant for a prescribed original compact core. The
kernel, metric, diffeomorphism and original metric are tied by their actual
analytic and pullback laws. This bundle does not assert that the cap is a Ricci
flow. -/
structure ClosedKernelCore (g : ℝ → SmoothRiemannianMetric I M)
    (a b : ℝ) (L : Set M) (C : ℝ) where
  /-- The closed target, allowed to vary with the approximation index. -/
  N : Type u
  /-- Topology of the retained target. -/
  [topology : TopologicalSpace N]
  /-- Charts on the retained target with the fixed target model. -/
  [charted : ChartedSpace H' N]
  [smooth : IsManifold J ∞ N]
  [t2 : T2Space N]
  [compact : CompactSpace N]
  [connected : ConnectedSpace N]
  /-- The same target metric family used by all kernel statements. -/
  metric : ℝ → SmoothRiemannianMetric J N
  locallySmooth : RicciFlow.Geometry.Metric.Family.LocallySmoothOn metric (Icc a b)
  /-- Uniform volume-rate control on the entire cap. -/
  volumeRateBound : ∀ t ∈ Icc a b, ∀ x : N, |volumeRateWithin metric a b t x| ≤ C
  /-- The actual chosen shared closed heat kernel. -/
  kernel : KernelFunction N
  isKernel : IsEvolvingHeatKernel metric a b kernel
  analytic : Pseudolocality.ClosedAnalyticOutputs metric kernel a b
  /-- The original source core and its actual image in the cap. -/
  source : TopologicalSpace.Opens M
  /-- The actual open image of the original core. -/
  target : TopologicalSpace.Opens N
  contains : L ⊆ source
  /-- The retained smooth identification of the original core with its image. -/
  core : Diffeomorph I J source target ∞
  pullback : ∀ t, Diffeomorph.pullbackMetricCross ((metric t).restrictOpen target) core =
    (g t).restrictOpen source

end RicciFlow.Analysis.Heat.Evolving
