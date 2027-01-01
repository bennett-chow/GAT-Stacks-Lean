/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualSliceChartDensity
import RicciFlow.VolumeDichotomy.RegularSliceCompactMass

/-! # Actual presenting-stage chart density equals the named row density -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- Native continuous distinguished chart density on an actual stage is
exactly the named ordinary heat-kernel density of that presenting row.
The chart coordinates are constructed from the actual support inclusion. -/
theorem ClosedNoncollapsedLimitPresentation.actual_chart_density_eq_sliceKernelDensity
    {h b : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (D : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh b Q) (i : ℕ)
    (φ : (closedPoleHeatPair hh (D.depth i) (D.metric i)
      (D.ricciFlow i) (D.pole i)).flow.RegularChart)
    (t : φ.times) (ht : (t : ℝ) < h)
    (hinterior : -((D.depth i : ℝ) + 1) < (t : ℝ)) (htopen : (t : ℝ) ∈ φ.openTimes)
    (y : φ.Carrier) :
    let J := Ico (-((D.depth i : ℝ) + 1)) h
    let hJI : J ⊆ (closedPoleSlab (D.depth i) h hh).carrier := fun _ hs => ⟨hs.1,hs.2.le⟩
    let μ := (closedPoleHeatPair hh (D.depth i) (D.metric i)
      (D.ricciFlow i) (D.pole i)).conjugate.restrict
      (closedPoleHeatPair hh (D.depth i) (D.metric i) (D.ricciFlow i) (D.pole i)).flow hJI
    φ.chartConjugateDensity hJI ordConnected_Ico μ t y =
      D.sliceKernelDensity t i
        (closedActualSliceCoordinates hh (D.depth i) (D.metric i) (D.ricciFlow i)
          (D.pole i) φ t ht y) := by
  exact closedActualSliceChart_native_density_eq hh (D.depth i) (D.metric i) (D.ricciFlow i)
    (D.pole i) φ t ht hinterior htopen y

end RicciFlow.VolumeDichotomy
