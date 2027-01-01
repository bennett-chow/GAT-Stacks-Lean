/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAllPoleKernelDensitiesOnPhysicalMetricCharts
import RicciFlow.VolumeDichotomy.ClosedOriginalKernelJointMeasurability
import RicciFlow.Geometry.Measure.ChartMass

/-! # Exact coordinate mass for every ordinary pole on a physical metric chart -/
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

/-- A compact coordinate set anywhere in the metric chart has exactly its original
kernel mass. The chart Jacobian uses the pulled-back physical metric and the pole
density is evaluated on the original slice. -/
theorem original_ordinary_kernel_compact_metric_coordinate_mass (dim : Module.finrank ℝ E = 4)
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
        ∀ (p : M.M) (K : Set (EuclideanSpace ℝ (Fin 4))), IsCompact K →
          K ⊆ (extChartAt (𝓡 4) p).target →
          let c := extChartAt (𝓡 4) p
          let μ := S.flow.kernel s pole.time before.le pole.point
          (∫⁻ y in K, ENNReal.ofReal (chartDensityOnE M.metric p y) *
            ENNReal.ofReal (S.flow.regularPartHeatKernel pole ⟨s,j (c.symm y)⟩)
            ∂modelHaar (E := EuclideanSpace ℝ (Fin 4))) = μ (j '' (c.symm '' K)) := by
  intro S s o e tubes M j hj distances pole before p K compact domain c μ
  let : BorelSpace M.M := ⟨rfl⟩
  have times : S.times = Iio h := P.originalOpenPairs_times full none
  have ord : S.times.OrdConnected := times.symm ▸ ordConnected_Iio
  have past (t : ℝ) (ht : t ∈ S.times) : ∃ r ∈ S.times, r < t :=
    ⟨t-1,times.ge ((sub_one_lt t).trans (times.le ht)),sub_one_lt t⟩
  let k (x : M.M) := S.flow.regularPartHeatKernel pole ⟨s,j x⟩
  have mk : Measurable k := measurable_original_two_point_heat_kernel S.flow ord past
    (fun _ => pole) (fun x => ⟨s,j x⟩) continuous_const
    ((S.flow.continuous_sliceInclusion s (isLeftAccumulationTime_of_leftOpen ord past s.2)).comp
      hj.continuous)
  have mass := P.original_ordinary_kernel_density_on_whole_metric_chart dim full terminal conc
    reg s o tubes M j hj distances pole before
  have cp : IsCompact (c.symm '' K) :=
    compact.image_of_continuousOn ((continuousOn_extChartAt_symm (I := 𝓡 4) p).mono domain)
  calc
    _ = ∫⁻ x in c.symm '' K, ENNReal.ofReal (k x) ∂riemannianVolumeMeasure (𝓡 4) M.M M.metric :=
      RicciFlow.Geometry.Measure.lintegral_chartDensity_comp_eq M.metric p compact domain
        (fun x => ENNReal.ofReal (k x)) mk.ennreal_ofReal
    _ = (μ.comap j) (c.symm '' K) := by
      change _ = ((S.flow.kernel s pole.time before.le pole.point).comap j) _
      rw [mass,withDensity_apply _ cp.measurableSet]
    _ = _ := hj.measurableEmbedding.comap_apply _ _

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
