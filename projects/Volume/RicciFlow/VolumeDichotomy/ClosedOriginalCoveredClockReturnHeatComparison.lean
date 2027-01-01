/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSignedClockOnActualCoveredLocus
import RicciFlow.VolumeDichotomy.Closing.OriginalRadiusClockKernel

/-! # Common-past heat comparison for the actual returning covered clock -/
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)


/-- A single short clock length gives an actual high-radius return point in the fixed
slice and heat comparison at every common earlier time. The estimate and the
reversible path refer to the same physical point in the covered chart family. -/
theorem original_covered_short_clock_return_with_heat_comparison
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    :
    let cc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ conc
    let A := P.original_strict_past_setting full cc
    let S := regularSpacetime A.ordConnected_times (P.originalOpenPairs_nontrivial full)
      A.regularPartsCompatible' none
    ∃ C > 0, ∀ {b l : ℝ}, b < 0 → 0 < l → ∃ δ > 0, ∀ (σ : ℕ → ℕ) (_ : StrictMono σ)
      (_ : ∀ κ : ℕ → ℕ, StrictMono κ →
        P.originalSelectedSmoothLocus full cc (σ ∘ κ) = P.originalSelectedSmoothLocus full cc σ)
      {ι : Type} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅)
      (_ : ∀ z ∈ P.originalSelectedSmoothLocus full cc σ, ∃ j, ∃ y : (K j).lim.Carrier,
        ∃ ht : (z.time : ℝ) ∈ interior (K j).lim.times,
          (K j).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = z)
      (R : (P.originalOpenPairs none).flow.SpaceTime → ℝ≥0∞)
      (_ : ∀ j (y : (K j).lim.Carrier) u, R ((K j).lim.toSpaceTime (y, u)) =
        P.originalAncientChartRadius σ (K j) u y)
      (z : CoveredRegularSpacetime (P.originalOpenPairs none).flow (range fun i => (K i).lim)
        (Module.finrank ℝ E)),
      let p := CoveredRegularSpacetime.nativePoint z
      S.time p ≤ b → ENNReal.ofReal (2 * l) < R p.val →
      ∀ q : (P.originalOpenPairs none).times, (q : ℝ) ≤ b → |S.time p - q| < δ →
        ∃ y : S.slice q, S.SurvivesTo p q y.val ∧ S.SurvivesTo y.val (S.time p) p ∧
          y.val.val ∈ P.originalSelectedSmoothLocus full cc σ ∧ ENNReal.ofReal l < R y.val.val ∧
          ∀ (a : (P.originalOpenPairs none).times) (ha : a ≤ p.val.time)
            (hb : a ≤ y.val.val.time),
            wassersteinOnePrimal
              ((P.originalOpenPairs none).flow.kernelProbability a p.val.time ha p.val.point)
              ((P.originalOpenPairs none).flow.kernelProbability a y.val.val.time hb
                y.val.val.point)
              ≤ ENNReal.ofReal (C * Real.sqrt |S.time p - q|) := by
  intro cc A S
  obtain ⟨C,hC,cost⟩ := P.original_radius_signed_clock_common_past_kernel_bound hdim full pole
    conc h17 hthree hε good W anchor
  refine ⟨C,hC,?_⟩
  intro b l before positive
  obtain ⟨r,hr,estimate⟩ := cost before positive
  obtain ⟨d,hd,paths⟩ := P.signed_short_clock_from_actual_covered_spacetime hdim full pole conc
    h17 hthree hε good W anchor before positive
  refine ⟨min d (r^2),lt_min hd (sq_pos_of_pos hr),?_⟩
  intro σ mono stable ι K cover R agree z p earlier high q qBefore close
  obtain ⟨y,out,back,selected,above⟩ := paths σ mono stable K cover R agree z earlier high q
    (close.trans_le (min_le_left _ _))
  refine ⟨y,out,back,selected,above,?_⟩
  obtain ⟨i,x,t,hit⟩ := P.covered_native_point_has_original_chart_coordinates σ K _ z
  obtain ⟨j,v,hv,arrive⟩ := cover _ selected
  let q' : (K j).lim.times := ⟨_,interior_subset hv⟩
  have fy : (y.val.val.time : ℝ) = (q : ℝ) := S.mem_slice.mp y.property
  have hitTime : (t : ℝ) = S.time p := congrArg (fun w => (w.time : ℝ)) hit
  have start : ENNReal.ofReal l < P.originalAncientChartRadius σ (K i) t x := by
    rw [← agree,hit]
    exact (ENNReal.ofReal_le_ofReal (by linarith : l ≤ 2*l)).trans_lt high
  have finish : ENNReal.ofReal l < P.originalAncientChartRadius σ (K j) q' v := by
    rw [← agree,arrive]
    exact above
  have tested := estimate σ mono stable (K i) (K j) x t v q'
    (hitTime.le.trans earlier) start (fy.le.trans qBefore) finish
  have transfer (u w : (P.originalOpenPairs none).flow.SpaceTime)
      (hu : (K i).lim.toSpaceTime (x,t) = u) (hv' : (K j).lim.toSpaceTime (v,q') = w)
      (ru : u ∈ (P.originalOpenPairs none).flow.regularPart)
      (rv : w ∈ (P.originalOpenPairs none).flow.regularPart)
      (toV : S.SurvivesTo ⟨u,ru⟩ w.time ⟨w,rv⟩) (toU : S.SurvivesTo ⟨w,rv⟩ u.time ⟨u,ru⟩)
      (small : |(u.time : ℝ) - w.time| < r^2) :
      ∀ (a : (P.originalOpenPairs none).times) (ha : a ≤ u.time) (hb : a ≤ w.time),
        wassersteinOnePrimal ((P.originalOpenPairs none).flow.kernelProbability a u.time ha u.point)
          ((P.originalOpenPairs none).flow.kernelProbability a w.time hb w.point) ≤
            ENNReal.ofReal (C * Real.sqrt |(u.time : ℝ) - w.time|) := by
    subst u
    subst w
    obtain ⟨_,_,h⟩ := tested
    exact h toV toU small
  have forward : S.SurvivesTo p y.val.val.time y.val := fy.symm ▸ out
  have small : |(p.val.time : ℝ) - y.val.val.time| < r^2 :=
    fy.symm ▸ close.trans_le (min_le_right _ _)
  intro a ha hb
  have bound := transfer p.val y.val.val hit arrive p.property y.val.property
    forward back small a ha hb
  exact bound.trans_eq (congrArg (fun v : ℝ => ENNReal.ofReal
    (C * Real.sqrt |(p.val.time : ℝ) - v|)) fy)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
