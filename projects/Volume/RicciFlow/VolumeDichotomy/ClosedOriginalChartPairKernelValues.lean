/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowTwoPointKernel
import RicciFlow.VolumeDichotomy.ClosedPresentationSmoothBalls

/-! # Ordinary closed-kernel values at the prescribed pair of chart points -/
noncomputable section
open Set Filter DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
  {a b : ℝ} (σ : ℕ → ℕ)
open Classical in
/-- The ordinary physical two-point heat kernel on row i. Its value is zero
when one of the chart times is unavailable. -/
def originalChartPairKernelValue (A B : ConvergenceChart
      (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (x : A.lim.Carrier) (y : B.lim.Carrier) (T s : ℝ) (i : ℕ) : ℝ :=
  if hp : T ∈ (A.chart i).times then
    if hy : s ∈ (B.chart i).times then P.originalKernel (σ i)
      (((A.chart i).slice ⟨T,hp⟩ (A.toCarrier i x)).val) T
      (((B.chart i).slice ⟨s,hy⟩ (B.toCarrier i y)).val) s else 0
  else 0

/-- The same zero-filled sequence works for every tolerance and converges to
the actual ordinary kernel of the limit, including a possible zero value. -/
theorem original_chart_pair_kernel_value_tendsto (hb : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (hσ : StrictMono σ) (A B : ConvergenceChart
      (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) (pair : HeatKernelPairTendsto A B)
    (x : A.lim.Carrier) (y : B.lim.Carrier) {s T : ℝ} (st : s < T)
    (hp : T ∈ A.lim.times) (hy : s ∈ interior B.lim.times) :
    Tendsto (P.originalChartPairKernelValue σ A B x y T s) atTop
      (𝓝 ((restrictFamily P.poleRows (Ioo a b) none).flow.regularPartHeatKernel
        (A.lim.toSpaceTime (x,⟨T,hp⟩)) (B.lim.toSpaceTime (y,⟨s,interior_subset hy⟩)))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  filter_upwards [P.original_window_actual_two_point_kernel_converges hb htimes σ hσ A B pair x y
    st hp hy ε pos] with i near
  obtain ⟨pt,py,estimate⟩ := near
  simpa only [originalChartPairKernelValue,dite_eq_left pt,dite_eq_left py,Real.dist_eq] using
    estimate

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
