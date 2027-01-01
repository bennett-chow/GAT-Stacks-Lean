/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicOriginalComparisonChart
import RicciFlow.VolumeDichotomy.ClosedCharacteristicOriginalAtlasWithSmoothImage

/-! # One actual direct closed-source window atlas through the original smooth points -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry Bamler.SmoothFlow
open scoped Topology NNReal Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- Actual whole-window admission supplies the native setting on these
same closed rows. No new tail or comparison map is selected. -/
theorem original_finite_window_setting_of_admitted_times
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E))) {a b : ℝ}
    (times : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b) :
    Setting (restrictFamily P.poleRows (Ioo a b))
      (restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)) ∅
      (bamlerHn (Module.finrank ℝ E)) := by
  let I₀ (o : Option ℕ) := o.elim (Iic (0 : ℝ))
    (fun i => (closedPoleSlab (P.depth i) 0 (le_refl 0)).carrier)
  let W := Ioo a b
  have room (o : Option ℕ) : W ⊆ I₀ o := fun _ ht => ((times o).ge ht).1.1
  have ambient (o : Option ℕ) : I₀ o ∩ W = W := inter_eq_right.mpr (room o)
  constructor
  · intro o
    change (I₀ o ∩ W).OrdConnected
    rw [ambient]
    exact ordConnected_Ioo
  · intro o
    change I₀ o ∩ W ⊆ (restrictFamily P.poleRows (Ioo a b) o).times
    exact fun _ ht => (times o).ge ht.2
  · intro i
    apply IsIntrinsic.isAlmostAlwaysIntrinsic
    intro t
    exact closedPoleHeatPair_intrinsic (le_refl 0) (P.depth i) (P.metric i) (P.ricciFlow i)
      (P.pole i) ⟨t, t.2.2⟩
  · intro o
    apply IsHConcentrated.restrict _ _ inter_subset_right
    cases o with
    | none => exact conc
    | some i => exact (P.row_concentrated_singleton i).1
  · intro o t ht
    obtain ⟨s, before, later⟩ := exists_between ht.2.1
    have member : s ∈ W := ⟨before, later.trans ht.2.2⟩
    exact ⟨s, ⟨room o member, member⟩, later⟩
  · rfl
  · have convergence := originalPairWindow_converges
      (P := P.poleRows) (C := P.comparison) P.converges W
    rw [empty_inter] at convergence
    exact convergence
  · intro t greatest
    obtain ⟨s, later, below⟩ := exists_between greatest.1.2.2
    have member : s ∈ W := ⟨greatest.1.2.1.trans later, below⟩
    exact (not_le_of_gt later (greatest.2 ⟨room none member, member⟩)).elim

/-- The exact direct closed-source finite-window comparison witness.
The covered set is explicit, so one can retain the same witness when its
prescribed original points are transported to a selected presentation. -/
def HasDirectOriginalWindowAtlas (a b : ℝ) (top : b ≤ 0)
    (Z : Set (Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))).flow.SpaceTime) : Prop :=
  ∃ times : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b,
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∃ (ι : Type) (_ : Countable ι)
      (K : ι → ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
        ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
          (Option.map σ)) ∅),
      (∀ z : (Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))).flow.SpaceTime,
        (z.time : ℝ) ∈ Ioo a b → z ∈ Z →
        ∃ i, ∃ y : (K i).lim.Carrier,
          ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
            (closedWindowRegularChartLift (Q := Q) top (times none) (K i).lim).toSpaceTime
              (y,⟨_,interior_subset ht⟩) = z) ∧
      (∀ i j, TransitionsTendstoId (K i) (K j)) ∧
      (∀ i j, HeatKernelPairTendsto (K i) (K j)) ∧
      (∀ i, TimewiseTendsto (K i)) ∧ (∀ i, IsOpen (K i).lim.times)

private theorem direct_window_atlas_mono (a b : ℝ) (top : b ≤ 0)
    {Z Z' : Set (Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))).flow.SpaceTime} (sub : Z ⊆ Z')
    (data : P.HasDirectOriginalWindowAtlas a b top Z') :
    P.HasDirectOriginalWindowAtlas a b top Z := by
  obtain ⟨times,σ,monoσ,ι,count,K,cover,trans,heat,time,op⟩ := data
  exact ⟨times,σ,monoσ,ι,count,K,
    (fun z inside smooth => cover z inside (sub smooth)),trans,heat,time,op⟩

private theorem original_smooth_point_on_selected_rows
    (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (κ : ℕ → ℕ) (monoκ : StrictMono κ)
    (z : (P.originalOpenPairs none).flow.SpaceTime)
    (smooth : z ∈ P.originalOpenSmoothLocus full conc) :
    z ∈ P.originalSelectedSmoothLocus full conc κ := by
  let S := P.original_strict_past_setting full conc
  exact isSmoothAt_comp_strictMono (P := P.originalOpenPairs)
    (C := P.originalOpenComparison) (J := ∅) (hI := S.ordConnected_times)
    (hIn := P.originalOpenPairs_nontrivial full) (hcompat := S.regularPartsCompatible')
    smooth monoκ

set_option backward.isDefEq.respectTransparency true in
private theorem original_smooth_locus_subset_subsequence
    (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (κ : ℕ → ℕ) (monoκ : StrictMono κ) :
    @Set.Subset (Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))).flow.SpaceTime
      (P.originalOpenSmoothLocus full conc)
      ((P.subsequence κ monoκ.tendsto_atTop).originalOpenSmoothLocus full conc) := by
  intro z smooth
  exact P.originalSelectedSmoothLocus_mem_subsequence full conc κ monoκ z
    (P.original_smooth_point_on_selected_rows full conc κ monoκ z smooth)

private theorem direct_window_atlas_from_double
    (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    {a b : ℝ} (top : b ≤ 0)
    (times : ∀ o, (restrictFamily P.originalOpenPairs (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (monoσ : StrictMono σ) {ι : Type} (count : Countable ι)
    (charts : ι → ConvergenceChart
      (fun o => restrictFamily P.originalOpenPairs (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.originalOpenPairs) P.originalOpenComparison
        (Ioo a b)).reindex (Option.map σ)) ∅)
    (cover : ∀ z : (restrictFamily P.originalOpenPairs (Ioo a b) none).flow.SpaceTime,
      ((P.originalOpenPairs none).flow.restrictSpaceTimeEquiv inter_subset_right z).val ∈
        P.originalOpenSmoothLocus full conc →
      ∃ i, ∃ y : (charts i).lim.Carrier,
        ∃ ht : (z.time : ℝ) ∈ interior (charts i).lim.times,
          (charts i).lim.toSpaceTime (y,⟨_,interior_subset ht⟩) = z)
    (op : ∀ i, IsOpen (charts i).lim.times) :
    P.HasDirectOriginalWindowAtlas a b top (P.originalOpenSmoothLocus full conc) := by
  let direct := P.original_closed_window_times_of_strict_past_window times
  let K i := P.original_window_chart_from_strict_past_window times σ (charts i)
  have setting :=
    (P.original_finite_window_setting_of_admitted_times conc direct).comp_strictMono monoσ
  have openChart (i : ι) : IsOpen (K i).lim.times := by
    have same := P.original_converted_window_lift_eq top times σ (charts i)
    have eqTimes : (charts i).lim.times = (K i).lim.times :=
      congrArg (fun c : (P.originalOpenPairs none).flow.RegularChart => c.times) same
    exact eqTimes ▸ op i
  refine ⟨direct,σ,monoσ,ι,count,K,?_,(fun i j => (K i).transitions_tendsto (K j)),
    (fun i j => (K i).heatKernelPairTendsto_of_isOpen setting (K j) (openChart j)),
    (fun i => (K i).timewise_tendsto setting),openChart⟩
  intro z inside smooth
  let z' : (restrictFamily P.originalOpenPairs (Ioo a b) none).flow.SpaceTime :=
    ⟨⟨z.time,⟨(P.originalOpenPairs none).subset z.time.property,inside⟩,
      z.time.property⟩,z.point⟩
  have member : ((P.originalOpenPairs none).flow.restrictSpaceTimeEquiv
      inter_subset_right z').val ∈ P.originalOpenSmoothLocus full conc := smooth
  obtain ⟨i,y,ht,hit⟩ := cover z' member
  obtain ⟨y',time,same⟩ := P.original_converted_window_chart_represents_same_point
    top times σ (charts i) (op i) z' y ⟨_,interior_subset ht⟩ hit
  exact ⟨i,y',time,same⟩

private theorem exists_direct_window_atlas_packet
    (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    {a b : ℝ} (hab : a < b) (top : b ≤ 0) :
    ∃ (κ : ℕ → ℕ), ∃ monoκ : StrictMono κ,
      let D := P.subsequence κ monoκ.tendsto_atTop
      D.HasDirectOriginalWindowAtlas a b top (P.originalOpenSmoothLocus full conc) := by
  obtain ⟨κ,monoκ,times,σ,monoσ,ι,count,charts,cover,_,_,_,op⟩ :=
    P.exists_same_point_atlas_on_original_strict_past_window full conc hab top
  let D := P.subsequence κ monoκ.tendsto_atTop
  have data := D.direct_window_atlas_from_double full conc top times σ monoσ count charts cover op
  have subset := P.original_smooth_locus_subset_subsequence full conc κ monoκ
  exact ⟨κ,monoκ,D.direct_window_atlas_mono a b top subset data⟩

/-- One honest late tail and one further comparison subsequence produce a
single direct closed-source atlas through every prescribed original smooth
point in the finite window. The lifted charts hit the identical original
points and clocks; their transition, ordinary heat and timewise comparisons
belong to those exact same rows and poles. -/
theorem exists_direct_window_atlas_through_original_smooth_points
    (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    {a b : ℝ} (hab : a < b) (top : b ≤ 0) :
    ∃ (κ : ℕ → ℕ), ∃ monoκ : StrictMono κ,
      let D := P.subsequence κ monoκ.tendsto_atTop
      ∃ times : ∀ o, (restrictFamily D.poleRows (Ioo a b) o).times = Ioo a b,
      ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∃ (ι : Type) (_ : Countable ι)
        (K : ι → ConvergenceChart (fun o => restrictFamily D.poleRows (Ioo a b) (o.map σ))
          ((restrictCorrespondence (P := D.poleRows) D.comparison (Ioo a b)).reindex
            (Option.map σ)) ∅),
        (∀ z : (P.originalOpenPairs none).flow.SpaceTime,
          (z.time : ℝ) ∈ Ioo a b → z ∈ P.originalOpenSmoothLocus full conc →
          ∃ i, ∃ y : (K i).lim.Carrier,
            ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
              (closedWindowRegularChartLift (Q := Q) top (times none) (K i).lim).toSpaceTime
                (y, ⟨_, interior_subset ht⟩) = z) ∧
        (∀ i j, TransitionsTendstoId (K i) (K j)) ∧
        (∀ i j, HeatKernelPairTendsto (K i) (K j)) ∧
        (∀ i, TimewiseTendsto (K i)) ∧ (∀ i, IsOpen (K i).lim.times) := by
  obtain ⟨κ,monoκ,data⟩ := P.exists_direct_window_atlas_packet full conc hab top
  exact ⟨κ,monoκ,data⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
