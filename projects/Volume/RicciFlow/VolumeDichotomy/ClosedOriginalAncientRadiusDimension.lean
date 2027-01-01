/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientRadiusRegularity
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientSignedLimit
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientActualPair
import RicciFlow.Bamler.MetricFlow.RegularChartTimeRestriction

/-! # Original curvature radius and the dimension of the actual limit slice

The convergence witness and the chart containing the point belong to the same
strict-past comparison. Dimension follows from the differential of a late
physical embedding. Open time restriction preserves this dimension at the same point.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- At an interior pole, a positive original radius bound along the converging
physical points yields the dimension of the original, untruncated limit.
The source manifold may use any finite-dimensional real inner-product model. -/
theorem original_localDimension_of_strict_past_positive_radius
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hterminal : Q.HasSingletonSlice h)
    (X : ∀ o, (P.originalOpenPairs o).flow.SpaceTime)
    (hx : P.originalOpenComparison.PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) ∅)
    {l : ℝ} (hl : 0 < l) (hrad : ∀ᶠ k in atTop, ENNReal.ofReal l ≤
      curvatureRadius (toSolutionOn (P.metric k) (closedPoleSlab (P.depth k) h hh))
        (X (some k)).point.val (X (some k)).time) :
    Q.flow.HasLocalDimension (P.originalOpenPoint none (X none)) (Module.finrank ℝ E) := by
  obtain ⟨hI, hIn, hc, σ, _, ι, _, K, cover, _⟩ :=
    P.exists_common_atlas_on_original_strict_past full hH
  obtain ⟨i, y, ht, he⟩ := cover (X none)
    (P.original_strict_past_isSmoothAt_of_positive_radius full hH hterminal X hx hl hrad hI hIn hc)
  have hd := P.original_strict_past_chart_dimension σ (K i) (interior_subset ht) y
  have dim : (P.originalOpenPairs none).flow.HasLocalDimension (X none) (Module.finrank ℝ E) :=
    ⟨(K i).lim, hd, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht),
      (y, ⟨_, interior_subset ht⟩), he⟩
  have times : (P.originalOpenPairs none).times = Iio h := P.originalOpenPairs_times full none
  have hopen : IsOpen (P.originalOpenPairs none).times := times.symm ▸ isOpen_Iio
  have hleft (s : (P.originalOpenPairs none).times) :
      IsLeftAccumulationTime (P.originalOpenPairs none).times s :=
    isLeftAccumulationTime_of_Ioo_subset (a := (s : ℝ)-1) (by linarith)
      (fun q hq => times.ge (hq.2.trans (times.le s.2)))
  exact (hasLocalDimension_restrict_iff (F := Q.flow)
    (inter_subset_right : Iio h ∩ Q.times ⊆ Q.times) (hI none)
    (hopen.preimage continuous_subtype_val) hleft (X none) (Module.finrank ℝ E)).mp dim

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
