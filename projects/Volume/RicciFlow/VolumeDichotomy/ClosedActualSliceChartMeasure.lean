/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualSliceChartCoordinates
import RicciFlow.Bamler.MetricFlow.LeftAccumulationTime

/-! # The ordinary distinguished measure of an actual closed-source chart -/
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Integral.Measure RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow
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

/-- Before the pole, mapping the actual distinguished source probability
by the literal support inclusion gives the ordinary heat-kernel measure. -/
theorem closedActualSlice_probability_map
    (s : (closedPoleSlab n h hh).carrier) (hs : (s : ℝ) < h) :
    letI := (closedPoleHeatPair hh n g hg p).flow.measurableSpace s
    ((closedPoleHeatPair hh n g hg p).conjugate.probability s).toMeasure.map
        (fun y => (y.val : N)) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) N (g s)).withDensity
        (fun y => ENNReal.ofReal
          (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth p h y s)) := by
  refine Measure.ext fun (A : Set N) hA => ?_
  have htop : IsGreatest (closedPoleSlab n h hh).carrier h :=
    isGreatest_Icc (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  exact (superRicciFlowHeatKernelPair_map_probability (M := N) ordConnected_Icc
    (metricFamilySmoothOn_of_forall_locallySmooth hg.locallySmooth)
    (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth)
    (hg.isSuperRicciFlowOn.mono interior_subset) htop p s hs A).trans
      (withDensity_apply _ hA).symm

variable (φ : (closedPoleHeatPair hh n g hg p).flow.RegularChart)
  (t : φ.times) (ht : (t : ℝ) < h)

/-- The constructed ordinary coordinates are open embeddings at a strict
interior source time; no embedding is supplied as geometric input. -/
theorem closedActualSliceCoordinates_openEmbedding
    (hinterior : -((n : ℝ) + 1) < (t : ℝ)) :
    IsOpenEmbedding (closedActualSliceCoordinates hh n g hg p φ t ht) := by
  have hacc : IsLeftAccumulationTime (closedPoleSlab n h hh).carrier (t : ℝ) :=
    isLeftAccumulationTime_of_Ioo_subset hinterior (fun s hs => ⟨hs.1.le,hs.2.le.trans ht.le⟩)
  let F := (closedPoleHeatPair hh n g hg p).flow
  let τ : (closedPoleSlab n h hh).carrier := ⟨t, φ.times_subset t.2⟩
  let met : MetricSpace (F.Slice τ) := F.metric τ
  let e : F.Slice τ ≃ᵢ RiemannianSlice (g t) := closedPoleFullSliceIsometry hh n g hg p τ ht
  have he : IsOpenEmbedding (fun z : F.Slice τ => e z) := e.toHomeomorph.isOpenEmbedding
  have hφ : IsOpenEmbedding (φ.slice t) := φ.isOpenEmbedding_slice t.2 hacc
  exact (RiemannianSlice.homeomorph (g t)).symm.isOpenEmbedding.comp (he.comp hφ)

end RicciFlow.VolumeDichotomy
