/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.TangentMetricRegularity
import RicciFlow.Bamler.MetricFlow.RegularChartMeasure
import RicciFlow.Bamler.MetricFlow.StarDimensionMinkowski
import RicciFlow.Bamler.MetricFlow.LeftAccumulationTime

/-! # What the spacetime codimension bound gives for metric singularities

A native n-dimensional spacetime regular chart is an intrinsic n-dimensional
metric chart on each left-accumulation slice. Consequently intrinsic metric
singularities form a subset of the spacetime n-singular set. This gives a
spacetime dimension bound; it does not assert the stronger all-slice spatial
Minkowski covers required by tangent line retention.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Genuine spacetime regularity supplies an intrinsic metric chart, using
the same slice map and metric and without changing the point or time. -/
theorem metricRegular_of_hasLocalDimension
    (hacc : ∀ t : I, IsLeftAccumulationTime I t) {w : F.SpaceTime} {n : ℕ}
    (hw : F.HasLocalDimension w n) : IsMetricRegularPoint n w.point := by
  obtain ⟨φ,hdim,_,⟨⟨y,s⟩,he⟩⟩ := hw
  rcases hdim with rfl
  cases he
  let : IsManifold (𝓡 φ.dim) 1 φ.Carrier := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle (𝓡 φ.dim) φ.Carrier) := inferInstance
  refine ⟨{ M := φ.Carrier, basepoint := y, metric := φ.metric s },φ.slice s,?_,rfl,?_⟩
  · exact φ.isOpenEmbedding_slice s.2 (hacc ⟨s,φ.times_subset s.2⟩)
  · exact φ.localIsometry s

/-- This is a one-sided inclusion. Metric regularity does not by itself
supply a Ricci-flow spacetime chart. -/
theorem metricSingular_spacetime_subset
    (hacc : ∀ t : I, IsLeftAccumulationTime I t) (n : ℕ) :
    {w : F.SpaceTime | ¬IsMetricRegularPoint n w.point} ⊆
      {w | ¬F.HasLocalDimension w n} := by
  intro w hw hlocal
  exact hw (metricRegular_of_hasLocalDimension hacc hlocal)

/-- The existing codimension input controls intrinsic metric singularities
as a spacetime set on the same strict-past flow. A separate time-fiber
covering argument is still needed for spatial Minkowski exponent below one. -/
theorem strictPast_metricSingular_starMinkowski_le {h : ℝ}
    (F : MetricFlow.{u} (Iio h))
    (hcodim : F.starMinkowskiDim {w | ¬F.HasLocalDimension w 4} ≤ 2) :
    F.starMinkowskiDim {w | ¬IsMetricRegularPoint 4 w.point} ≤ 2 := by
  exact (starMinkowskiDim_mono
    (metricSingular_spacetime_subset (F := F)
      (fun t => isLeftAccumulationTime_of_isOpen isOpen_Iio t.2) 4)).trans hcodim

end RicciFlow.VolumeDichotomy
