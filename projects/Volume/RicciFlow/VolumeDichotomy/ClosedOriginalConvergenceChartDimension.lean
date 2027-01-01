/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualSliceChartDimension
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasWindow
import RicciFlow.Bamler.MetricFlow.RegularChartTimeLift
import RicciFlow.Bamler.MetricFlow.ConvergenceChart

/-! # Dimension on the original convergence charts

At a strict-past time, a late source chart is an open ordinary
Riemannian chart. Its dimension passes to the limit via the differential
of the comparison map. This works on the same subsequence as the atlas.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair DifferentialGeometry
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A limit chart through an actual point has the original manifold
dimension. The closed rows may have different lower time endpoints. -/
theorem original_convergence_chart_dimension
    (K : ConvergenceChart P.poleRows P.comparison ∅) {t : ℝ}
    (ht : t ∈ K.lim.times) (htop : t < h) (y : K.lim.Carrier) :
    K.lim.dim = Module.finrank ℝ E := by
  have depth : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  obtain ⟨i, he, hi⟩ := (K.eventually_embedding.and
    (depth.eventually (eventually_gt_atTop (-t)))).exists
  have hd := closedActualSliceChart_dim_eq hh (P.depth i) (P.metric i) (P.ricciFlow i) (P.pole i)
    (K.chart i) ⟨t, he.1 ht⟩ htop (by change -((P.depth i : ℝ) + 1) < t; linarith) (K.toCarrier i y)
  have e := (he.2.2.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv.finrank_eq
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin K.lim.dim)) =
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (K.chart i).dim)) at e
  simp only [finrank_euclideanSpace_fin] at e
  exact e.trans hd

/-- The same dimension conclusion holds for every member of the common
atlas of a strict-past window. Time restriction lifts its stage chart to
the actual source without changing its carrier, time coordinate or metric. -/
theorem original_window_convergence_chart_dimension {a b : ℝ}
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex (Option.map σ)) ∅)
    {t : ℝ} (ht : t ∈ K.lim.times) (htop : t < h) (y : K.lim.Carrier) :
    K.lim.dim = Module.finrank ℝ E := by
  have depth : Tendsto (fun i => (P.depth (σ i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (P.depth_tendsto.comp hσ.tendsto_atTop)
  obtain ⟨i, he, hi⟩ := (K.eventually_embedding.and
    (depth.eventually (eventually_gt_atTop (-t)))).exists
  let R := restrictFamily P.poleRows (Ioo a b) (some (σ i))
  have ho : IsOpen R.times := (htimes _).symm ▸ isOpen_Ioo
  have hl (s : R.times) : IsLeftAccumulationTime R.times s := by
    have hin : (s : ℝ) ∈ Ioo a b := (htimes _).le s.2
    exact isLeftAccumulationTime_of_Ioo_subset hin.1 (fun q hq =>
      (htimes _).ge ⟨hq.1, hq.2.trans hin.2⟩)
  let φ := (K.chart i).liftTimeRestrictionOfLeftAccumulation
    (F := (P.poleRows (some (σ i))).flow)
    (hJI := show R.times ⊆ (P.poleRows (some (σ i))).times from inter_subset_right)
    (ho.preimage continuous_subtype_val) hl
  have hd := closedActualSliceChart_dim_eq hh (P.depth (σ i)) (P.metric (σ i))
    (P.ricciFlow (σ i)) (P.pole (σ i)) φ ⟨t, he.1 ht⟩ htop
    (by change -((P.depth (σ i) : ℝ) + 1) < t; linarith) (K.toCarrier i y)
  have e := (he.2.2.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv.finrank_eq
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin K.lim.dim)) =
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (K.chart i).dim)) at e
  simp only [finrank_euclideanSpace_fin] at e
  exact e.trans hd

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
