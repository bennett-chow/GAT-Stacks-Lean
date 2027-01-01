/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCoveredPotentialSublevelWindow
import RicciFlow.VolumeDichotomy.ClosedOriginalCoveredClockReturnHeatComparison

/-! # A fixed terminal window for all short-clock returns from a potential sublevel -/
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


/-- The same fixed terminal window contains all sufficiently short returns from
the localized high-radius set. Its base, radius, and allowed time displacement
are chosen before the atlas, the starting point, and the target slice. -/
theorem original_positive_radius_clock_footpoints_in_one_window
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (polePoint : Q.flow.Slice ⟨0, full.ge (mem_Iic.mpr le_rfl)⟩)
    (lo cap : ℝ) {b l : ℝ} (past : b < 0) (pos : 0 < l) :
    let cc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ conc
    let data := P.original_strict_past_setting full cc
    let S := regularSpacetime data.ordConnected_times (P.originalOpenPairs_nontrivial full)
      data.regularPartsCompatible' none
    let pastPoint (z : (P.originalOpenPairs none).flow.SpaceTime) :
        (closedLimitStrictPast Q full).SpaceTime := ⟨⟨z.time,z.time.2.1⟩,z.point⟩
    ∃ a : Iio (0 : ℝ), (a : ℝ) < lo ∧ ∃ D : ℝ≥0, ∃ δ > 0, ∀ (σ : ℕ → ℕ) (_ : StrictMono σ)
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
      let x := CoveredRegularSpacetime.nativePoint z
      let A := range fun i => (K i).lim
      let F := coveredDistinguishedPotential (P.originalOpenPairs none)
        (data.ordConnected_times none) A (Module.finrank ℝ E) W
      S.time x ∈ Icc lo b → F z ≤ cap → ENNReal.ofReal (2*l) < R x.val →
      ∀ q : (P.originalOpenPairs none).times, (q : ℝ) ∈ Icc lo b → |S.time x - q| < δ →
        ∃ y : S.slice q, S.SurvivesTo y.val (S.time x) x ∧
          y.val.val ∈ P.originalSelectedSmoothLocus full cc σ ∧ ENNReal.ofReal l < R y.val.val ∧
          pastPoint y.val.val ∈ closedPastPoleCoverWindow Q full polePoint a D := by
  intro cc data S pastPoint
  obtain ⟨a,before,D,window⟩ := P.original_covered_potential_sublevel_in_earlier_terminal_window
    (by rw [hdim]; norm_num) full cc pole polePoint lo cap W
  obtain ⟨C,hC,returning⟩ := P.original_covered_short_clock_return_with_heat_comparison hdim
    full pole conc h17 hthree hε good W anchor
  obtain ⟨d,hd,paths⟩ := returning past pos
  refine ⟨a,before,D + ⟨C,hC.le⟩,min d 1,lt_min hd zero_lt_one,?_⟩
  intro σ mono stable ι K cover R agree z x A F clock potential high q band near
  obtain ⟨y,_,back,selected,above,cost⟩ := paths σ mono stable K cover R agree z clock.2 high
    q band.2 (near.trans_le (min_le_left _ _))
  refine ⟨y,back,selected,above,?_⟩
  have inside := window σ mono K z clock.1 potential
  have fy : (y.val.val.time : ℝ) = (q : ℝ) := S.mem_slice.mp y.property
  let s : (P.originalOpenPairs none).times := ⟨a,a.2,full.ge (mem_Iic.mpr a.2.le)⟩
  have sx : s ≤ x.val.time := before.le.trans clock.1
  have sy : s ≤ y.val.val.time := before.le.trans (band.1.trans_eq fy.symm)
  have root : Real.sqrt |S.time x - q| ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (near.le.trans (min_le_right _ _))
  have bounded := (cost s sx sy).trans (ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_right hC.le root))
  exact Closing.closedPastPoleCoverWindow_transport_of_common_base_cost Q full polePoint a
    (pastPoint x.val) (pastPoint y.val.val) sx sy hC.le inside bounded

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
