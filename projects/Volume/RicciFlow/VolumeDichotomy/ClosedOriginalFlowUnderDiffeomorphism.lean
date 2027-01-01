/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalKernelUnderDiffeomorphism
import RicciFlow.Bamler.MetricFlow.RicciFlowOn
import RicciFlow.Bamler.MetricFlow.FlowIsometry
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness

/-! # An isometry of the actual metric flows under a change of closed-source model

The same diffeomorphism identifies all spatial slices. Its pushforward
carries every earlier conjugate measure, including the Dirac measure at age zero.
-/

noncomputable section
open Set MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
universe u

namespace RicciFlow.VolumeDichotomy
variable {E F H G : Type*} {M N : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NeZero (Module.finrank ℝ E)] [NeZero (Module.finrank ℝ F)]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  [CompactSpace N] [ConnectedSpace N]

/-- A cross-model diffeomorphism with its literal pullback metric induces
a flow isometry of independently chosen closed kernels on the same interval. -/
def original_metricFlow_pullbackIsometry
    (g : ℝ → SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    {T : Set ℝ} (hT : T.OrdConnected)
    (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g T)
    (hg' : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) T)
    {K : KernelFunction N} (hK : IsEvolvingHeatKernelOn g T K)
    {K' : KernelFunction M} (hK' : IsEvolvingHeatKernelOn
      (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) T K') :
    FlowIsometry (metricFlowOfRicciFlowOn hT hg' hK') (metricFlowOfRicciFlowOn hT hg hK) where
  slice t := {
    toEquiv := Φ.toEquiv
    isometry_toFun := fun x y =>
      (DifferentialGeometry.riemannianEDistOf_pullbackMetricCross (g t) Φ x y).symm }
  map_kernel s t hst x := by
    let : MeasurableSpace M := borel M
    let : MeasurableSpace N := borel N
    let : BorelSpace M := ⟨rfl⟩
    let : BorelSpace N := ⟨rfl⟩
    change Measure.map (Φ : M → N)
      ((metricFlowOfRicciFlowOn hT hg' hK').kernel s t hst x) =
      (metricFlowOfRicciFlowOn hT hg hK).kernel s t hst (Φ x)
    rw [metricFlowOfRicciFlowOn_kernel hT hg' hK' hst x,
      metricFlowOfRicciFlowOn_kernel hT hg hK hst (Φ x)]
    rcases hst.eq_or_lt with rfl | hlt
    · simp only [conjugateKernelMeasure]
      exact Measure.map_dirac' Φ.continuous.measurable x
    · exact original_conjugateKernelMeasure_map_diffeomorph g Φ hlt.le
        (hK s t hlt (hT.out s.2 t.2)) (hK' s t hlt (hT.out s.2 t.2)) x

end RicciFlow.VolumeDichotomy
