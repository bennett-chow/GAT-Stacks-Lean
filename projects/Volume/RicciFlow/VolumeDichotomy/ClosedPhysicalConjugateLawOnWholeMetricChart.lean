/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAllPoleKernelDensitiesOnPhysicalMetricCharts
import RicciFlow.VolumeDichotomy.ClosedOriginalKernelMixtureOnAMetricSlice

/-! # Every conjugate law on a prescribed physical metric chart -/
noncomputable section
open Set Filter Function Metric MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.SmoothFlow RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- For any conjugate heat flow on a restricted time interval, its earlier chart
density is the integral of the original two-point kernel against its own later
probability. Both measures and the kernel refer to the same physical slices. -/
theorem original_conjugate_law_density_on_whole_metric_chart (dim : Module.finrank ℝ E = 4)
    (full : Q.times = Iic h) (terminal : Q.HasSingletonSlice h)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (reg : BamlerCurvatureRadiusStatement E N) :
    let S := P.originalOpenPairs none
    ∀ {J : Set ℝ} (inc : J ⊆ S.times) (law : (S.flow.restrict inc).ConjugateHeatFlow)
      (s t : J), s < t →
    let a : S.times := ⟨s,inc s.2⟩
    let b : S.times := ⟨t,inc t.2⟩
    ∀ (o : S.flow.Slice a)
      (_tubes : HasCubicCoordinateTubeBound o
        (range (SliceManifold.toSlice (F := S.flow) (n := 4) a.2))ᶜ)
      (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → S.flow.Slice a)
      (_hj : Topology.IsOpenEmbedding j)
      (_distances : ∀ p : M.M, ∃ B ∈ 𝓝 p, ∀ y ∈ B, ∀ z ∈ B,
        edist (j y) (j z) = riemannianEDistOf M.metric y z),
    let k (p : S.flow.Slice b) (y : M.M) := S.flow.regularPartHeatKernel ⟨b,p⟩ ⟨a,j y⟩
    let m := (law.probability t).toMeasure
    let ν := riemannianVolumeMeasure (𝓡 4) M.M M.metric
    (∀ᵐ y ∂ν, Integrable (fun p => k p y) m) ∧
      (law.probability s).toMeasure.comap j =
        ν.withDensity (fun y => ENNReal.ofReal (∫ p, k p y ∂m)) := by
  intro S J inc law s t prior a b o tubes M j hj distances k m ν
  let : BorelSpace M.M := ⟨rfl⟩
  let : IsLocallyFiniteMeasure ν := riemannianVolumeMeasure_isLocallyFiniteMeasure M.metric
  have times := P.originalOpenPairs_times full none
  have ord : S.times.OrdConnected := times.symm ▸ ordConnected_Iio
  have past (r : ℝ) (hr : r ∈ S.times) : ∃ q ∈ S.times, q < r :=
    ⟨r-1,times.ge ((sub_one_lt r).trans (times.le hr)),sub_one_lt r⟩
  have result := original_terminal_probability_density_on_metric_chart S.flow ord past a b
    prior (law.probability t) j hj.continuous hj.measurableEmbedding ν (fun p =>
      P.original_ordinary_kernel_density_on_whole_metric_chart dim full terminal conc reg
        a o tubes M j hj distances ⟨b,p⟩ prior)
  refine ⟨result.1,?_⟩
  rw [law.reproduction s t prior.le]
  exact result.2

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
