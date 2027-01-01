/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.FullBamlerThreeSplitUnitRadius
import RicciFlow.VolumeDichotomy.ClosedOrdinaryKernelOnWholeMetricChart
import RicciFlow.VolumeDichotomy.ClosedAllPoleNativeRegularMass
import RicciFlow.VolumeDichotomy.ClosedCubicTubesOnPhysicalSolitonSlices

/-! # Actual closed-limit transition measures on complete metric charts -/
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

/-- For a later pole of the original open flow, the cubic estimate for the native
deletion identifies the entire chart measure, with its actual earlier physical time,
metric, embedding and ordinary heat kernel. -/
theorem original_ordinary_kernel_density_on_whole_metric_chart (dim : Module.finrank ℝ E = 4)
    (full : Q.times = Iic h) (terminal : Q.HasSingletonSlice h)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (reg : BamlerCurvatureRadiusStatement E N) :
    let S := P.originalOpenPairs none
    ∀ (s : S.times) (o : S.flow.Slice s),
      let e := SliceManifold.toSlice (F := S.flow) (n := 4) s.2
      HasCubicCoordinateTubeBound o (range e)ᶜ →
      ∀ (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → S.flow.Slice s),
      Topology.IsOpenEmbedding j →
      (∀ p : M.M, ∃ B ∈ 𝓝 p, ∀ y ∈ B, ∀ z ∈ B,
        edist (j y) (j z) = riemannianEDistOf M.metric y z) →
      ∀ (pole : S.flow.SpaceTime) (before : (s : ℝ) < pole.time),
        (S.flow.kernel s pole.time before.le pole.point).comap j =
          (riemannianVolumeMeasure (𝓡 4) M.M M.metric).withDensity
            (fun x => ENNReal.ofReal (S.flow.regularPartHeatKernel pole ⟨s,j x⟩)) := by
  intro S s o e tubes M j hj distances pole before
  have neg : S.times = Iio h := P.originalOpenPairs_times full none
  have ord : S.times.OrdConnected := neg.symm ▸ ordConnected_Iio
  have past (t : ℝ) (ht : t ∈ S.times) : ∃ r ∈ S.times, r < t :=
    ⟨t-1,neg.ge ((sub_one_lt t).trans (neg.le ht)),sub_one_lt t⟩
  obtain ⟨inhabited,null⟩ := P.original_kernel_null_off_native_four_slice dim full terminal conc
    reg.toUnitSplitStatic reg.toClosedPastThreeSplitUnitRegularity s ⟨pole.time,pole.time.2.2⟩
    before pole.point
  let : Nonempty (SliceManifold S.flow s 4) := inhabited
  exact metric_model_ordinary_kernel_eq_density_on_whole_chart S.flow ord
    (P.originalOpenPairs_nontrivial full none) past s pole before M j hj distances null o tubes

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
