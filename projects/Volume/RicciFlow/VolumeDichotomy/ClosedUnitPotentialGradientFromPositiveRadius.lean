/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedUnitPotentialGradientOnWindowChartImage
import RicciFlow.VolumeDichotomy.ClosedWindowChartAtPositiveOriginalRadius
import RicciFlow.VolumeDichotomy.ClosedVaryingPoleRepresentative

/-! # A positive original radius yields the native unit-slice gradient estimate -/
noncomputable section
open Set Filter DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- A positive tail on a physical representative of the given unit-slice point
gives the gradient bound in the native strict-past metric. The window and its chart
are produced on the same closed-source presentation. -/
theorem unit_potential_gradient_of_original_radius_tail
    (full : Q.times = Iic 0) (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (pole : Q.HasSingletonSlice 0) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (y : Q.flow.Slice ⟨-1, full.ge (by norm_num)⟩)
    (Z : ∀ o, (P.poleRows o).flow.SpaceTime)
    (target : Z none = (⟨⟨-1, full.ge (by norm_num)⟩, y⟩ : Q.flow.SpaceTime))
    (conv : P.comparison.PointConvergesWithin (fun o => (Z o).time) (fun o => (Z o).point) ∅)
    {l : ℝ} (pos : 0 < l) (radius : ∀ᶠ i in atTop, ENNReal.ofReal l ≤
      P.rowCurvatureRadius i (Z (some i))) :
    let S := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let s : S.times := ⟨-1,by norm_num,full.ge (by norm_num)⟩
    let n := Module.finrank ℝ E
    let f (x : SliceManifold S.flow (-1) n) :=
      distinguishedUnitPotential n full (SliceManifold.toSlice (F := S.flow) s.2 x) - W
    ∃ x : SliceManifold S.flow (-1) n, SliceManifold.toSlice (F := S.flow) s.2 x = y ∧
      normGradSqFun (SliceManifold.metric S.flow (-1) n) f x ≤ f x := by
  intro S s n f
  obtain ⟨α,mono,setting,times⟩ := P.exists_original_open_window_setting full conc
    (by norm_num : (-2 : ℝ) < 0) (le_refl 0)
  let D := P.subsequence α mono.tendsto_atTop
  let rows i := closedPoleHeatPair (le_refl 0) (P.depth i) (P.metric i) (P.ricciFlow i) (P.pole i)
  obtain ⟨Y,agree,selected,stage⟩ := original_selected_representative_on_varying_rows rows Q
    P.comparison α mono Z conv
  have high : ∀ᶠ i in atTop, ENNReal.ofReal l ≤ D.rowCurvatureRadius i (Y (some i)) := by
    filter_upwards [mono.tendsto_atTop.eventually radius] with i hi
    exact hi.trans_eq ((congrArg (P.rowCurvatureRadius (α i)) (stage i)).symm)
  let t : Q.times := ⟨-1, full.ge (by norm_num)⟩
  obtain ⟨σ,hσ,K,p,ht,hit⟩ := D.exists_window_chart_at_positive_original_radius full conc pole
    (le_refl 0) setting times t (by norm_num [t]) y Y (agree.trans target) selected pos high
  obtain ⟨x,matchPoint,bound⟩ := D.unit_potential_gradient_at_window_chart_image full
    (hε.comp mono.tendsto_atTop) (mono.tendsto_atTop.eventually good) W
    (anchor.comp mono.tendsto_atTop) (le_refl 0) times σ hσ K ht p
  exact ⟨x,matchPoint.trans hit,bound⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
