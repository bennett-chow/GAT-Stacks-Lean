/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCharacteristicFootpointLocalization
import RicciFlow.VolumeDichotomy.ClosedCharacteristicWindowSlicePacking
import RicciFlow.VolumeDichotomy.ClosedOriginalNativeSliceClosureInChosenCover
import RicciFlow.VolumeDichotomy.ClosedCompactClosureFromNativeClockSlices

/-! # Compact closure of localized sets of positive original radius -/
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


/-- The spacetime closure of a bounded potential sublevel above a fixed positive
original radius on a compact physical time band is compact inside the given
smooth atlas. All fixed-slice footpoints use the same terminal-pole window. -/
theorem original_covered_high_radius_potential_sublevel_compact_closure
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (polePoint : Q.flow.Slice ⟨0, full.ge (mem_Iic.mpr le_rfl)⟩)
    (σ : ℕ → ℕ) (mono : StrictMono σ)
      (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
        P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) (σ ∘ κ) =
          P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) σ)
      {ι : Type} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅)
      (cover : ∀ z ∈ P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) σ,
        ∃ j, ∃ y : (K j).lim.Carrier,
        ∃ ht : (z.time : ℝ) ∈ interior (K j).lim.times,
          (K j).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = z)
      (R : (P.originalOpenPairs none).flow.SpaceTime → ℝ≥0∞)
      (agree : ∀ j (y : (K j).lim.Carrier) u, R ((K j).lim.toSpaceTime (y, u)) =
        P.originalAncientChartRadius σ (K j) u y)
    (lo b cap floor : ℝ) (before : b < 0) (positive : 0 < floor) :
    let cc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ conc
    let data := P.original_strict_past_setting full cc
    let A := range fun i => (K i).lim
    let F := coveredDistinguishedPotential (P.originalOpenPairs none) (data.ordConnected_times none)
      A (Module.finrank ℝ E) W
    let e := (CoveredRegularSpacetime.nativePoint : CoveredRegularSpacetime
      (P.originalOpenPairs none).flow A (Module.finrank ℝ E) → _)
    IsCompact (closure {z | CoveredSpacetime.clock z ∈ Ioo lo b ∧ F z < cap ∧
      ENNReal.ofReal floor < R (e z).val}) := by
  classical
  intro cc data A F e
  let S := regularSpacetime data.ordConnected_times (P.originalOpenPairs_nontrivial full)
      data.regularPartsCompatible' none
  let G := (P.originalOpenPairs none).flow
  let X := CoveredRegularSpacetime G A (Module.finrank ℝ E)
  let B := {z : X | CoveredSpacetime.clock z ∈ Ioo lo b ∧ F z < cap ∧
    ENNReal.ofReal floor < R (e z).val}
  let l := floor/2
  have lp : 0 < l := half_pos positive
  obtain ⟨a,_,D,δ,dp,returns⟩ := P.original_positive_radius_clock_footpoints_in_one_window
    hdim full pole conc h17 hthree hε good W anchor polePoint lo cap before lp
  let r := min (l/8) (min 1 (Real.sqrt (-b)/2))
  have root : 0 < Real.sqrt (-b) := Real.sqrt_pos.mpr (neg_pos.mpr before)
  have rp : 0 < r := lt_min (by positivity) (lt_min zero_lt_one (half_pos root))
  have narrow : (Module.finrank ℝ E : ℝ) * r < l := by
    rw [hdim]
    norm_num
    linarith [show r ≤ l/8 from min_le_left _ _]
  have upper : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have test : (r/2)^2 ≤ (1/2 : ℝ)^2 :=
    (sq_le_sq₀ (half_pos rp).le (by norm_num)).mpr (by linarith)
  have capTime : b + r^2 < 0 := by
    have small : r < Real.sqrt (-b) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self root)
    have squares := (sq_lt_sq₀ rp.le root.le).mpr small
    rw [Real.sq_sqrt (neg_nonneg.mpr before.le)] at squares
    linarith
  obtain ⟨_,_,fixed⟩ := P.original_selected_compact_slice_in_terminal_window hdim full pole cc
    polePoint a D lp rp narrow test capTime
  have emb : Topology.IsOpenEmbedding e := CoveredRegularSpacetime.isOpenEmbedding_nativePoint
  have inBand : Icc lo b ⊆ interior (P.originalOpenPairs none).times := by
    rw [P.originalOpenPairs_times full none]
    change Icc lo b ⊆ interior (Iio (0 : ℝ))
    rw [isOpen_Iio.interior_eq]
    exact fun _ ht => ht.2.trans_lt before
  obtain ⟨compact,inside⟩ := compact_closure_inside_open_of_fixed_slice_clock_paths S
    (range e) emb.isOpen_range (Icc lo b) isCompact_Icc inBand (e '' B)
    (by rintro _ ⟨z,hz,rfl⟩; exact ⟨hz.1.1.le,hz.1.2.le⟩) (by
      intro t time
      let q : (P.originalOpenPairs none).times := ⟨t,interior_subset (inBand time)⟩
      let pastPoint (w : G.SpaceTime) : (closedLimitStrictPast Q full).SpaceTime :=
        ⟨⟨w.time,w.time.2.1⟩,w.point⟩
      let T : Set G.regularPart := {y | y ∈ S.slice t ∧
        y.val ∈ P.originalSelectedSmoothLocus full cc σ ∧ ENNReal.ofReal l < R y.val ∧
        pastPoint y.val ∈ closedPastPoleCoverWindow Q full polePoint a D}
      have chart (y : G.regularPart) (hy : y ∈ T) :
          ∃ i, ∃ x : (K i).lim.Carrier, ∃ ht : t ∈ (K i).lim.times,
            (K i).lim.toSpaceTime (x,⟨t,ht⟩) = y.val ∧
            ENNReal.ofReal l < P.originalAncientChartRadius σ (K i) t x := by
        obtain ⟨i,x,ht,hit⟩ := cover y.val hy.2.1
        have timeY : (y.val.time : ℝ) = t := S.mem_slice.mp hy.1
        have radius := hy.2.2.1.trans_eq ((congrArg R hit).symm.trans (agree i x _))
        have atTime (v : ℝ) (eqn : (y.val.time : ℝ) = v) :
            ∃ ht : v ∈ (K i).lim.times, (K i).lim.toSpaceTime (x,⟨v,ht⟩) = y.val ∧
              ENNReal.ofReal l < P.originalAncientChartRadius σ (K i) v x := by
          subst v
          exact ⟨interior_subset ht,hit,radius⟩
        exact ⟨i,x,atTime t timeY⟩
      let ts : Iio (0 : ℝ) := ⟨t,time.2.trans_lt before⟩
      have packed := fixed σ mono stable ts time.2 T (fun _ hy => hy.1) (by
        intro y hy
        obtain ⟨i,x,ht,hit,hR⟩ := chart y hy
        exact ⟨K i,x,⟨t,ht⟩,hit,hR⟩) (fun _ hy => hy.2.2.2)
      let Tq := ((↑) : S.slice t → G.regularPart) ⁻¹' T
      have retained := P.native_slice_closure_high_radius_mem_covered full cc pole σ mono
        stable K cover q lp Tq (fun y hy => chart y.val hy)
      refine ⟨δ,dp,closure Tq,packed.2.2,retained,?_⟩
      rintro _ ⟨z,hz,rfl⟩ near
      have high : ENNReal.ofReal (2*l) < R (e z).val := by
        rw [show 2*l = floor by dsimp [l]; ring]
        exact hz.2.2
      obtain ⟨y,back,selected,above,window⟩ := returns σ mono stable K cover R agree z
        ⟨hz.1.1.le,hz.1.2.le⟩ hz.2.1.le high q time near
      exact ⟨y,subset_closure (show y ∈ Tq from ⟨y.property,selected,above,window⟩),back⟩)
  have pre := emb.isEmbedding.isInducing.isCompact_preimage' compact inside
  apply pre.of_isClosed_subset isClosed_closure
  exact closure_minimal (fun z hz => subset_closure (mem_image_of_mem e hz))
    (isClosed_closure.preimage emb.continuous)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
