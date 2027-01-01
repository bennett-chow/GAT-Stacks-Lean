/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientSpacetimeRadiusPacking
import RicciFlow.VolumeDichotomy.ClosedOriginalChartPotentialSublevelWindow
import RicciFlow.VolumeDichotomy.ClosedOriginalChartRadiusZeroMass
import RicciFlow.VolumeDichotomy.ClosedOriginalSelectedChartSmoothLocus
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceDomain

/-! # Integrated positive-radius shell packing along the prescribed chart maps -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

private def spacetimeRadiusPacking {X : Type*} (vol : ℝ → Set X → ℝ≥0∞)
    (times : Set ℝ) (allowed : ℝ≥0 → ℝ → X → Prop) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∃ c : ℝ≥0, 0 < c ∧ ∀ r : ℝ≥0, 0 < r → r < 1 →
    ∀ T : Set ℝ, MeasurableSet T → T ⊆ times → ∀ S : ℝ → Set X,
      (∀ t ∈ T, ∀ z ∈ S t, allowed (c*r) t z) →
      (∫⁻ t in T, vol t (S t)) ≤ ENNReal.ofReal (B * (r : ℝ)^3 * Real.sqrt r)

private theorem spacetimeRadiusPacking_mono {X : Type*} {vol : ℝ → Set X → ℝ≥0∞}
    {times smaller : Set ℝ} {allowed selected : ℝ≥0 → ℝ → X → Prop}
    (pack : spacetimeRadiusPacking vol times allowed) (sub : smaller ⊆ times)
    (map : ∀ R t, t ∈ smaller → ∀ z, selected R t z → allowed R t z) :
    spacetimeRadiusPacking vol smaller selected := by
  obtain ⟨B,hB,c,hc,bound⟩ := pack
  refine ⟨B,hB,c,hc,?_⟩
  intro r hr small T meas inside S active
  exact bound r hr small T meas (inside.trans sub) S fun t ht z hz =>
    map (c*r) t (inside ht) z (active t ht z hz)

private abbrev pastPair (Q : MetricFlowPair.{u} (Iic h)) :=
  Q.restrict (Iio_subset_Iic_self (a := h))

private def physicalPackingVolume (Q : MetricFlowPair.{u} (Iic h))
    (ord : (pastPair Q).times.OrdConnected) (non : (pastPair Q).times.Nontrivial)
    (compat : ∀ φ ψ : (pastPair Q).flow.RegularChart,
      φ.toRegularPartChart.Compatible ψ.toRegularPartChart) :=
  ((pastPair Q).flow.regularPartSpacetime ord non compat).sliceVolume

private def closedRowPackingTest (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h) (D : ℝ≥0)
    (r : ℝ≥0) (_ : ℝ) (z : (pastPair Q).flow.regularPart) : Prop :=
  let past : (closedLimitStrictPast Q full).SpaceTime := ⟨⟨z.val.time,z.val.time.2.1⟩,z.val.point⟩
  z.val ∈ P.originalOpenSmoothLocus full hH ∧ past ∈ closedPastPoleCoverWindow Q full p s D ∧
    ∃ Y : ∀ o, (P.poleRows o).flow.SpaceTime,
      @Eq Q.flow.SpaceTime (Y none) ⟨⟨z.val.time,z.val.time.2.2⟩,z.val.point⟩ ∧
      P.comparison.PointConvergesWithin (fun o => (Y o).time) (fun o => (Y o).point) ∅ ∧
      limsup (fun i => P.rowCurvatureRadius i (Y (some i))) atTop < r

private theorem physical_closed_row_packing (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hdim : Module.finrank ℝ E = 4) (hpole : Q.HasSingletonSlice h)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h) (D : ℝ≥0)
    (ord : (pastPair Q).times.OrdConnected) (non : (pastPair Q).times.Nontrivial)
    (compat : ∀ φ ψ : (pastPair Q).flow.RegularChart,
      φ.toRegularPartChart.Compatible ψ.toRegularPartChart) :
    spacetimeRadiusPacking (physicalPackingVolume Q ord non compat)
      (Iio h) (closedRowPackingTest P full hH p s D) :=
  P.original_ancient_low_radius_spacetime_packing full hH hdim hpole h17 hthree p s D

private theorem original_packing_radius_witness
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hpole : Q.HasSingletonSlice h) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full hH (σ ∘ κ) = P.originalSelectedSmoothLocus full hH σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : Iio h) (y : K.lim.Carrier) (ht : (t : ℝ) ∈ K.lim.times) (r : ℝ≥0)
    (rad : P.originalAncientChartRadius σ K t y ∈ Ioo 0 (r : ℝ≥0∞))
    (z : (Q.restrict (Iio_subset_Iic_self (a := h))).flow.SpaceTime)
    (eqn : K.lim.toSpaceTime (y,⟨t,ht⟩) = z) :
    let Z := P.subsequence σ hσ.tendsto_atTop
    z ∈ Z.originalOpenSmoothLocus full hH ∧
      ∃ Y : ∀ o, (Z.poleRows o).flow.SpaceTime,
        @Eq Q.flow.SpaceTime (Y none) (⟨⟨z.time,z.time.2.2⟩,z.point⟩ : Q.flow.SpaceTime) ∧
        Z.comparison.PointConvergesWithin (fun o => (Y o).time) (fun o => (Y o).point) ∅ ∧
        limsup (fun i => Z.rowCurvatureRadius i (Y (some i))) atTop < r := by
  intro Z
  let τ : (Q.restrict (Iio_subset_Iic_self (a := h))).times :=
    ⟨t,t.2,full.ge (mem_Iic.mpr t.2.le)⟩
  have regular := P.original_subsequence_smooth_of_positive_atlas_radius full hH hpole σ hσ
    stable K τ y ht rad.1
  obtain ⟨Y,atPoint,conv,lim⟩ := P.original_chart_radius_has_closed_representatives
    full σ hσ K y ⟨t,ht⟩
  rw [← eqn]
  exact ⟨regular,Y,atPoint,conv,lim.trans_lt rad.2⟩

private def selectedRadiusPackingTest
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (cap : ℝ) (R : ℝ≥0) (t : ℝ) (z : (pastPair Q).flow.regularPart) : Prop :=
  let ord := (P.original_strict_past_setting full hH).ordConnected_times none
  let density := nonterminalDensity ord (P.originalOpenPairs none).conjugate
  ∃ j, ∃ y : (K j).lim.Carrier, ∃ ht : t ∈ interior (K j).lim.times,
    (K j).lim.toSpaceTime (y,⟨t,interior_subset ht⟩) = z.val ∧
    P.originalAncientChartRadius σ (K j) t y ∈ Ioo 0 (R : ℝ≥0∞) ∧
    -Real.log (density z.val) - (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(h-t)) ≤ cap

private theorem original_selected_packing_point_test
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hdim : Module.finrank ℝ E = 4) (hpole : Q.HasSingletonSlice h)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full hH (σ ∘ κ) = P.originalSelectedSmoothLocus full hH σ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (ageMax cap : ℝ) :
    ∃ (s : Iio h) (D : ℝ≥0), ∀ r t, t ∈ Ico (h-ageMax) h → ∀ z,
      selectedRadiusPackingTest P full hH σ K cap r t z →
        closedRowPackingTest (P.subsequence σ hσ.tendsto_atTop) full hH p s D r t z := by
  let F := (pastPair Q).flow
  let ord := (P.original_strict_past_setting full hH).ordConnected_times none
  let density := nonterminalDensity ord (P.originalOpenPairs none).conjugate
  obtain ⟨s,D,window⟩ := P.original_chart_potential_sublevels_in_one_terminal_window
    (by rw [hdim]; norm_num) full hH hpole p ageMax cap
  refine ⟨s,D,?_⟩
  rintro r t inside z ⟨j,y,admitted,hit,radius,potential⟩
  let φ := (K j).lim
  let jp : t ∈ φ.times := interior_subset admitted
  have capAt : -Real.log (pullFun φ id density (t,y)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(h-t)) ≤ cap := by
    rw [SmoothConvergence.pullFun,dite_eq_left jp]
    simp only [id_eq]
    rw [hit]
    exact potential
  have win := window σ hσ (K j) t admitted y inside capAt
  have witness := P.original_packing_radius_witness full hH hpole σ hσ stable (K j)
    ⟨t,inside.2⟩ y jp r radius z.val hit
  let past (z : F.SpaceTime) : (closedLimitStrictPast Q full).SpaceTime :=
    ⟨⟨z.time,z.time.2.1⟩,z.point⟩
  have member := congrArg (fun z => past z ∈ closedPastPoleCoverWindow Q full p s D) hit
  exact ⟨witness.1,member.mp win,witness.2⟩

private theorem original_reindexed_physical_closed_row_packing
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hdim : Module.finrank ℝ E = 4) (hpole : Q.HasSingletonSlice h)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩)
    (s : Iio h) (D : ℝ≥0) :
    let data := P.original_strict_past_setting full hH
    spacetimeRadiusPacking (physicalPackingVolume Q (data.ordConnected_times none)
      (P.originalOpenPairs_nontrivial full none) (data.regularPartsCompatible' none))
      (Iio h) (closedRowPackingTest (P.subsequence σ hσ.tendsto_atTop) full hH p s D) :=
  (P.subsequence σ hσ.tendsto_atTop).physical_closed_row_packing
    full hH hdim hpole h17 hthree p s D _ _ _

/-- On a bounded time and potential sublevel of the selected atlas the actual positive
chart radii give integrated ordinary volume of order r³√r. The same comparison maps
give the potential, the row radii, and the point used in the terminal window. -/
theorem original_selected_potential_sublevel_spacetime_radius_packing
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hdim : Module.finrank ℝ E = 4) (hpole : Q.HasSingletonSlice h)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full hH (σ ∘ κ) = P.originalSelectedSmoothLocus full hH σ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (ageMax cap : ℝ) :
    let F := (P.originalOpenPairs none).flow
    let data := P.original_strict_past_setting full hH
    let reg := regularSpacetime (P := P.originalOpenPairs) data.ordConnected_times
      (P.originalOpenPairs_nontrivial full) data.regularPartsCompatible' none
    let density := nonterminalDensity (data.ordConnected_times none)
      (P.originalOpenPairs none).conjugate
    ∃ B : ℝ, 0 < B ∧ ∃ c : ℝ≥0, 0 < c ∧ ∀ r : ℝ≥0, 0 < r → r < 1 →
      ∀ (T : Set ℝ), MeasurableSet T → T ⊆ Ico (h-ageMax) h → ∀ S : ℝ → Set F.regularPart,
        (∀ t ∈ T, ∀ z ∈ S t, ∃ j, ∃ y : (K j).lim.Carrier, ∃ ht : t ∈ interior (K j).lim.times,
          (K j).lim.toSpaceTime (y,⟨t,interior_subset ht⟩) = z.val ∧
          P.originalAncientChartRadius σ (K j) t y ∈ Ioo 0 ((c*r : ℝ≥0) : ℝ≥0∞) ∧
          -Real.log (density z.val) - (Module.finrank ℝ E : ℝ)/2 *
            Real.log (4*Real.pi*(h-t)) ≤ cap) →
        (∫⁻ t in T, reg.sliceVolume t (S t)) ≤ ENNReal.ofReal (B * (r : ℝ)^3 * Real.sqrt r) := by
  intro F data reg density
  obtain ⟨s,D,locate⟩ := P.original_selected_packing_point_test full hH hdim hpole
    σ hσ stable K p ageMax cap
  exact spacetimeRadiusPacking_mono (P.original_reindexed_physical_closed_row_packing
    full hH hdim hpole h17 hthree σ hσ p s D) (fun _ ht => ht.2) locate

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
