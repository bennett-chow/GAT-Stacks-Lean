/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedVaryingPoleRepresentative
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientChartRadius
import RicciFlow.VolumeDichotomy.ClosedOriginalZeroRadiusSliceMass

/-! # Representing the atlas radius on the original rows and discarding its zero set -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- At any prescribed chart coordinate, the chart formula is the radius limsup
of actual representatives in the corresponding closed presentation. -/
theorem original_chart_radius_has_closed_representatives
    (full : Q.times = Iic h) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (p : K.lim.Carrier) (t : K.lim.times) :
    let D := P.subsequence σ hσ.tendsto_atTop
    let x := K.lim.toSpaceTime (p,t)
    ∃ Y : ∀ o, (D.poleRows o).flow.SpaceTime,
      @Eq Q.flow.SpaceTime (Y none) (P.originalOpenPoint none x) ∧
      D.comparison.PointConvergesWithin (fun o => (Y o).time) (fun o => (Y o).point) ∅ ∧
      limsup (fun i => D.rowCurvatureRadius i (Y (some i))) atTop =
        P.originalAncientChartRadius σ K t p := by
  classical
  intro D x
  obtain ⟨xs, hx, _, radius⟩ := P.original_chart_radius_open_representatives full σ hσ K p t
  let X := extend (P := fun o => P.originalOpenPairs (o.map σ)) x xs
  let w o := P.originalOpenPoint (o.map σ) (X o)
  let rows k := closedPoleHeatPair hh (P.depth k) (P.metric k) (P.ricciFlow k) (P.pole k)
  have hw := P.original_strict_past_point_converges σ hσ X hx
  obtain ⟨Y,base,cv,eq⟩ := original_reindexed_point_on_varying_rows rows Q P.comparison σ w hw
  refine ⟨Y,base,cv,?_⟩
  have same (i : ℕ) : D.rowCurvatureRadius i (Y (some i)) =
      P.rowCurvatureRadius (σ i) (w (some i)) :=
    congrArg (P.rowCurvatureRadius (σ i)) (eq i)
  exact (congrArg (fun f : ℕ → ℝ≥0∞ => limsup f atTop) (funext same)).trans radius

private theorem zero_locus_of_point_in_common_limit (full : Q.times = Iic h)
    (w : (closedLimitStrictPast Q full).SpaceTime) (Y : ∀ o, (P.poleRows o).flow.SpaceTime)
    (base : @Eq Q.flow.SpaceTime (Y none) (closedPastOriginalPoint Q full w))
    (cv : P.comparison.PointConvergesWithin (fun o => (Y o).time) (fun o => (Y o).point) ∅)
    (rad : limsup (fun i => P.rowCurvatureRadius i (Y (some i))) atTop = 0) :
    w ∈ P.originalZeroRadiusLocus full := ⟨Y,base,cv,rad⟩

/-- A single null set on each earlier slice works simultaneously for all chosen
chart coordinates of the specified closed selection. Every later pole, even a
terminal pole, assigns that set transition mass zero. -/
theorem original_chart_radius_positive_ae_on_selected_slices
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4)) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (s : Iio h) :
    let τ : Q.times := ⟨s, full.ge (mem_Iic.mpr s.2.le)⟩
    let positive (y : Q.flow.Slice τ) := ∀ (K : ConvergenceChart
      (fun o => P.originalOpenPairs (o.map σ)) (P.originalOpenComparison.reindex (Option.map σ)) ∅)
      (p : K.lim.Carrier) (hs : (s : ℝ) ∈ K.lim.times),
      (K.lim.slice ⟨s, hs⟩ p : Q.flow.Slice τ) = y → 0 < P.originalAncientChartRadius σ K s p
    (∀ᵐ y ∂(Q.conjugate.probability τ : Measure (Q.flow.Slice τ)), positive y) ∧
      ∀ (t : Q.times) (hst : τ < t) (x : Q.flow.Slice t), ∀ᵐ y ∂Q.flow.kernel τ t hst.le x,
        positive y := by
  intro τ positive
  let D := P.subsequence σ hσ.tendsto_atTop
  let bad := {y : Q.flow.Slice τ | (⟨s, y⟩ : (closedLimitStrictPast Q full).SpaceTime) ∈
    D.originalZeroRadiusLocus full}
  obtain ⟨mass, kernels⟩ := D.original_zero_radius_slice_measure hdim full hpole hH h17 hthree s
  have outside (y : Q.flow.Slice τ) (hy : y ∉ bad) : positive y := by
    intro K p hs eq
    apply pos_iff_ne_zero.mpr
    intro zero
    obtain ⟨Y, same, conv, rad⟩ :=
      P.original_chart_radius_has_closed_representatives full σ hσ K p ⟨s, hs⟩
    apply hy
    refine D.zero_locus_of_point_in_common_limit full ⟨s,y⟩ Y ?_ conv (rad.trans zero)
    apply same.trans
    exact congrArg (fun z : Q.flow.Slice τ => (⟨τ,z⟩ : Q.flow.SpaceTime)) eq
  refine ⟨(measure_eq_zero_iff_ae_notMem.mp mass).mono outside, ?_⟩
  intro t hst x
  exact (measure_eq_zero_iff_ae_notMem.mp (kernels t hst x)).mono outside

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
