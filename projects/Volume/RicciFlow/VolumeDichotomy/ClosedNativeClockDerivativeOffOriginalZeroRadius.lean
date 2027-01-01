/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedNativeClockDerivativeAtWindowPoint
import RicciFlow.VolumeDichotomy.ClosedFiniteWindowChartOfOriginalRadiusTail
import RicciFlow.VolumeDichotomy.ClosedOriginalZeroRadiusSliceMass

/-! # Native physical clock monotonicity outside the original zero-radius locus -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- At every nonzero-radius point of an actual native chart, the age-weighted potential
has a nonpositive physical clock derivative, with the original limit probability held fixed. -/
theorem native_clock_derivative_off_original_zero_radius (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (pole : Q.HasSingletonSlice 0) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W)) :
    let S := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let ord : S.times.OrdConnected := ordConnected_Iio.inter (full.symm ▸ ordConnected_Iic)
    ∀ (φ : S.flow.RegularChart) (q : ℝ) (ht : q ∈ interior φ.times) (y : φ.Carrier),
      let τ : Iio (0 : ℝ) := ⟨q,(φ.times_subset (interior_subset ht)).1⟩
      (⟨τ,φ.slice ⟨q,interior_subset ht⟩ y⟩ : (closedLimitStrictPast Q full).SpaceTime) ∉
        P.originalZeroRadiusLocus full →
      ∃ d ≤ 0, HasDerivAt (fun r => ageWeightedClockPotentialValue (Module.finrank ℝ E) W r
        (pullFun φ id (nonterminalDensity ord S.conjugate) (r,y))) d q := by
  intro S ord φ q ht y τ outside
  have neg : q < 0 := τ.2
  let x := φ.slice ⟨q,interior_subset ht⟩ y
  have band : q ∈ Ioo (q-1) (q/2) := ⟨by linarith,by linarith⟩
  have cap : q/2 ≤ 0 := by linarith
  let z : (closedLimitStrictPast Q full).SpaceTime := ⟨τ, x⟩
  obtain ⟨X,hit,conv,_⟩ := P.exists_row_point_at_same_time conc (closedPastOriginalPoint Q full z)
  let r i := P.rowCurvatureRadius i (X (some i))
  have pos : 0 < limsup r atTop := pos_iff_ne_zero.mpr fun zero => outside ⟨X,hit,conv,zero⟩
  obtain ⟨β,m,limit⟩ := (MapClusterPt.limsup (u := r) (f := atTop)).tendsto_subseq
  obtain ⟨l,_,lp,small⟩ := ENNReal.lt_iff_exists_real_btwn.mp pos
  have high := limit.eventually (Ioi_mem_nhds small)
  let B := P.subsequence β m.tendsto_atTop
  let rows i := closedPoleHeatPair (le_refl 0) (P.depth i) (P.metric i) (P.ricciFlow i) (P.pole i)
  obtain ⟨Y,same,selected,stage⟩ := original_selected_representative_on_varying_rows rows Q
    P.comparison β m X conv
  have floor : ∀ᶠ i in atTop, ENNReal.ofReal l ≤ B.rowCurvatureRadius i (Y (some i)) := by
    filter_upwards [high] with i hi
    exact (le_of_lt hi).trans_eq ((congrArg (P.rowCurvatureRadius (β i)) (stage i)).symm)
  let t : Q.times := ⟨q, full.ge (show q ≤ 0 from neg.le)⟩
  obtain ⟨α,k,tm,σ,mono,K,p,kt,point⟩ := B.exists_finite_window_chart_of_original_radius_tail
    full conc pole t x Y (same.trans hit) selected (ENNReal.ofReal_pos.mp lp) floor band cap
  let D := B.subsequence α k.tendsto_atTop
  exact D.native_clock_derivative_at_window_chart_image full conc
    ((hε.comp m.tendsto_atTop).comp k.tendsto_atTop)
    (k.tendsto_atTop.eventually (m.tendsto_atTop.eventually good)) W
    ((anchor.comp m.tendsto_atTop).comp k.tendsto_atTop) cap tm σ mono K kt p φ y ht point

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
