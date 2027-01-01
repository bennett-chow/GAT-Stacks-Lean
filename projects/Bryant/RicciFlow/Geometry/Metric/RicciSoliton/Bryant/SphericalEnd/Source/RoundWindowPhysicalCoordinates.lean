/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundWindowPhysicalCenter
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundPhysicalBand
import RicciFlow.Geometry.Metric.Convergence.HeatLagWindow
import RicciFlow.Geometry.Metric.Convergence.BilinearFrameBounds

/-! # Physical Euclidean heat charts containing a marked earlier round label -/
noncomputable section
open Set Filter MeasureTheory Real Bamler DifferentialGeometry Manifold Metric TopologicalSpace
open DifferentialGeometry.Geometry RicciFlow.Geometry.Metric
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
open SphericalEnd
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
private abbrev E₄ := Euc 4

/-- The whole-link convergent physical sheet gives genuine local charts at each heat lag
in the prescribed compact positive interval. The same physical label lies in their inner balls. -/
theorem RadiusAtlas.MarkedRoundWindowSlice.exists_affine_physical_heat_charts
    {D : B.RadiusAtlas p} {s : Iio (0 : ℝ)} {q : RoundLink} (A : D.MarkedRoundWindowSlice s q)
    (L : E₄ ≃L[ℝ] E₄) {d r α upper β : ℝ} (hd : 0 < d) (hr : 0 < r) (hα : 0 < α)
    (hβ : β ∈ Ioo 0 1)
    (hfit : sqrt upper * ‖(L : E₄ →L[ℝ] E₄)‖ * (2 * r) ≤ d)
    (hU : closedBall (roundPolarMap (q, 0)) d ⊆ roundBandOpen (-1) 1)
    (hmodel : ∀ y ∈ closedBall (roundPolarMap (q, 0)) d, ∀ v : E₄,
      let b := pullbackMetricCoefficients (cylinderSliceMetric s) roundPolarDiffeomorph.symm y
      (1-β/8)*‖v‖^2 ≤ b (L v) (L v) ∧ b (L v) (L v) ≤ (1+β/8)*‖v‖^2) :
    ∃ f : ℕ → E₄ → S.Space, ∀ᶠ n in atTop,
      IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ (f n) (roundBandOpen (-1) 1) ∧
      InjOn (f n) (roundBandOpen (-1) 1) ∧
      ∀ τ ∈ Icc α upper, ∀ hτ : 0 < τ,
        let e := heatChartAffine (roundPolarMap (q, 0)) L (sqrt τ) (sqrt_pos.mpr hτ)
        MapsTo e (closedBall (0 : E₄) (2 * r)) (roundBandOpen (-1) 1) ∧
        (∀ x ∈ closedBall (0 : E₄) (2 * r), ∀ v : E₄,
          let w := pullbackMetricCoefficients ((B.originalSolution (D.index n)).base.metric s)
            (f n) (e x) (L v) (L v)
          ‖v‖^2 ≤ (1+β)*w ∧ w ≤ (1+β)*‖v‖^2) ∧
        ∃ z ∈ closedBall (0 : E₄) (r/4), f n (e z) =
          B.chartPointAt (D.chart (A.index A.markedIndex)) n s A.label := by
  classical
  let W := roundBandOpen (-1) 1
  let o := roundPolarMap (q, 0)
  let K (j : A.Index) := D.chart (A.index j)
  let : ∀ j, Nonempty (K j).lim.Carrier := A.nonempty
  obtain ⟨f,_,_,_,_,hF,hconv,hinner⟩ := B.exists_round_physical_band_with_inner_cores D.setting
    (tendsto_const_nhds (x := (s : ℝ))) (show (s : ℝ) ≤ 0 from s.2.le) s.2 K A.interior A.equiv
    A.dist_eq A.covers
    (show (-1:ℝ) < 1 by norm_num)
  obtain ⟨V,ho,hV,HV⟩ := exists_uniform_affine_heat_window o L hr hd hα hfit
  have hcap := hinner (K A.markedIndex) (A.interior _) {A.label} isCompact_singleton
    V (hV.trans hU) (fun x hx => by
      obtain rfl := mem_singleton_iff.mp hx
      change roundPolarMap (A.equiv ((D.chart (A.index A.markedIndex)).lim.slice
        ⟨s,interior_subset (A.interior A.markedIndex)⟩ A.label)) ∈ (V : Set E₄)
      rw [A.centered]
      exact ho)
  have hcoeff := eventually_frame_quadratic_bounds hconv (isCompact_closedBall o d) hU
    (L : E₄ →L[ℝ] E₄) hβ hmodel
  refine ⟨f,?_⟩
  filter_upwards [hF,hcap,hcoeff] with n hn hcap' hco
  refine ⟨hn.1,hn.2.1,?_⟩
  intro τ hτ hpos e
  obtain ⟨houter,hsmall⟩ := HV _ hτ hpos
  refine ⟨fun x hx => hU (houter hx), fun x hx v => hco _ (houter hx) v,?_⟩
  obtain ⟨w,hw,hw'⟩ := hcap' (mem_image_of_mem _ (mem_singleton A.label))
  obtain ⟨v,hv,rfl⟩ := hsmall hw
  exact ⟨v,hv,hw'⟩
end BryantBlueprint.PhysicalSourceSlabs
