/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSignedShortClockToPositiveOriginalSlice
import RicciFlow.VolumeDichotomy.ClosedCoveredPointOriginalChartCoordinates

/-! # Two-sided short clock on the actual covered spacetime of the selected charts -/
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)


/-- At every point of the actual covered spacetime above the common radius threshold,
the signed short clock returns a point of the prescribed fixed slice. Its inverse path
ends at the same original point, and the original radius at the footpoint stays positive. -/
theorem signed_short_clock_from_actual_covered_spacetime
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    {b l : ℝ} (bh : b < 0) (hl : 0 < l) :
    let cc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ conc
    let A := P.original_strict_past_setting full cc
    let S := regularSpacetime A.ordConnected_times (P.originalOpenPairs_nontrivial full)
      A.regularPartsCompatible' none
    ∃ δ > 0, ∀ (σ : ℕ → ℕ) (_ : StrictMono σ)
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
      ∀ q : (P.originalOpenPairs none).times, |S.time p - q| < δ →
        ∃ y : S.slice q, S.SurvivesTo p q y.val ∧ S.SurvivesTo y.val (S.time p) p ∧
          y.val.val ∈ P.originalSelectedSmoothLocus full cc σ ∧ ENNReal.ofReal l < R y.val.val := by
  intro cc A S
  obtain ⟨δ, positive, paths⟩ := P.signed_short_clock_to_positive_original_slice hdim full pole
    conc h17 hthree hε good W anchor bh hl
  refine ⟨δ, positive, ?_⟩
  intro σ mono stable ι K cover R identify z p before high q near
  obtain ⟨j, x, t, hit⟩ := P.covered_native_point_has_original_chart_coordinates σ K _ z
  have time : (t : ℝ) = S.time p := congrArg (fun w => (w.time : ℝ)) hit
  have large := high.trans_eq ((congrArg R hit).symm.trans (identify j x t))
  obtain ⟨reg, forward, inverse, inside, above⟩ := paths σ mono stable K cover R identify
    j x t (time.le.trans before) large q (by rw [time]; exact near)
  let p' := (⟨(K j).lim.toSpaceTime (x, t), reg⟩ : (P.originalOpenPairs none).flow.regularPart)
  let y := S.survivalPoint p' q
  have reached : S.SurvivesTo p' q y := forward
  have same : p' = p := Subtype.ext hit
  refine ⟨⟨y, S.mem_slice.mpr reached.time_eq⟩, same ▸ reached, ?_, inside, above⟩
  have back : S.SurvivesTo y (S.time p') p' := inverse
  exact same ▸ back

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
