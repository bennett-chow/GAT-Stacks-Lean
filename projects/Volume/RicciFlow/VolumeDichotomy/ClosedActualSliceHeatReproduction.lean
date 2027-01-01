/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualSliceChartMeasure
import RicciFlow.Analysis.Heat.EvolvingHeatPDE
import RicciFlow.Bamler.MetricFlow.LeftAccumulationTime

/-! # Classical source heat solutions on the actual support rows

A smooth heat solution on a closed source slab reproduces by the original
two-point kernels. Restricting the actual support-flow heat solution to a
native regular chart therefore gives the scalar heat equation in that
chart, including the effect of its time-dependent identification.
-/
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow
open DifferentialGeometry.Analysis.Parabolic ProbabilityTheory
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h : ℝ} (hh : 0 ≤ h) (n : ℕ)
  (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
  (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier) (p : N)

/-- The underlying-point map of an actual earlier support slice pushes
every transition row to the ordinary two-time kernel measure. -/
theorem closedActualSlice_transition_map
    (s t : (closedPoleSlab n h hh).carrier) (hst : s < t)
    (x : (closedPoleHeatPair hh n g hg p).flow.Slice t) :
    let K := heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth
    letI := (closedPoleHeatPair hh n g hg p).flow.measurableSpace s
    ((closedPoleHeatPair hh n g hg p).flow.kernel s t hst.le x).map (fun y => (y.val : N)) =
      timeKernel (sliceVolume g) K s t x.val := by
  intro K
  have htop : IsGreatest (closedPoleSlab n h hh).carrier h :=
    isGreatest_Icc (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc
    hg.locallySmooth (s : ℝ) s.2 (t : ℝ) t.2 hst.le
  have hm := (isReproducingDensity_of_isEvolvingHeatKernel hK).measurable s
    (left_mem_Icc.mpr hst.le) t (right_mem_Icc.mpr hst.le) hst
  have H : timeKernel (sliceVolume g) K s t x.val =
      (sliceVolume g s).withDensity (fun y => ENNReal.ofReal (K x.val t y s)) := by
    rw [timeKernel_of_lt _ _ (show (s : ℝ) < t from hst), densityKernel]
    exact Kernel.withDensity_apply _ (measurable_uncurry_ofReal hm) x.val
  rw [H]
  refine Measure.ext fun A hA => ?_
  exact (superRicciFlowHeatKernelPair_map_kernel (M := N) ordConnected_Icc
    (metricFamilySmoothOn_of_forall_locallySmooth hg.locallySmooth)
    (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth)
    (hg.isSuperRicciFlowOn.mono interior_subset) htop p hst x A).trans
      (withDensity_apply _ hA).symm

/-- Evaluate an ordinary smooth heat solution against a genuine earlier support
row at any later point of the native closed-flow support. -/
theorem closedActualSlice_heat_reproduction
    (s t : (closedPoleSlab n h hh).carrier) (hst : s < t)
    (u : ℝ → N → ℝ) (hu : IsHeatOn (RealTimeInterval.closed s t hst.le) (leviCivitaFamily g) u)
    (x : (closedPoleHeatPair hh n g hg p).flow.Slice t) :
    u t x.val = ∫ y, u s y.val ∂(closedPoleHeatPair hh n g hg p).flow.kernel s t hst.le x := by
  let F := (closedPoleHeatPair hh n g hg p).flow
  let met : MetricSpace (F.Slice s) := F.metric s
  let ms : MeasurableSpace (F.Slice s) := F.measurableSpace s
  let : BorelSpace (F.Slice s) := F.borelSpace s
  let : BorelSpace N := ⟨rfl⟩
  let e : F.Slice s ≃ᵢ RiemannianSlice (g s) :=
    closedPoleFullSliceIsometry hh n g hg p s ((show (s : ℝ) < t from hst).trans_le t.2.2)
  have hm : Measurable (fun y : F.Slice s => (y.val : N)) :=
    ((RiemannianSlice.homeomorph (g s)).symm.continuous.comp e.continuous).measurable
  have hk := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc
    hg.locallySmooth (s : ℝ) s.2 (t : ℝ) t.2 hst.le
  have hmeas := (hu.sliceSmooth s (left_mem_Icc.mpr hst.le)).continuous.aestronglyMeasurable
    (μ := (F.kernel s t hst.le x).map (fun y => (y.val : N)))
  have heq := eq_integral_timeKernel_of_isHeatOn hk le_rfl hst.le le_rfl hu x.val
  have hrow := closedActualSlice_transition_map hh n g hg p s t hst x
  exact heq.trans ((congrArg (fun μ : Measure N => ∫ y, u s y ∂μ) hrow.symm).trans
    (integral_map hm.aemeasurable hmeas))

end RicciFlow.VolumeDichotomy
