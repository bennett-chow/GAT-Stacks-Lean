/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCountedStarSpacetimePacking
import RicciFlow.VolumeDichotomy.ClosedOriginalLowRadiusLimitCover

/-! # Spacetime volume of the original small-radius locus

The common counted cover is selected for the whole spacetime set before
sampling time. Centers meeting that set satisfy the necessary source margin.
The ordinary time integral therefore keeps the full parabolic time factor.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
open RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
  {a : ℝ} (hab : a < h)
  (hS : Setting (restrictFamily P.poleRows (Ioo a h))
    (restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a h)) ∅
    (bamlerHn (Module.finrank ℝ E)))
  (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a h) o).times = Ioo a h)
local notation "rows" => restrictFamily P.poleRows (Ioo a h)
local notation "corr" => restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a h)
local notation "hord" => hS.ordConnected_times
local notation "hNon" => (fun o => Set.Nontrivial.mono
  (Set.Infinite.nontrivial (Ioo_infinite hab))
  (le_of_eq (Eq.symm (htimes o))))
local notation "hCompat" => hS.regularPartsCompatible'
local notation "reg" => regularSpacetime (P := rows) hord hNon hCompat

/-- The literal original small-row-radius locus has spacetime packing of
order r³sqrt(r). Both constants precede the radius, time band and tested set;
the original comparisons and representative rows are unchanged. -/
theorem original_window_spacetime_volume_of_small_row_limsup
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h) (A : ℝ≥0) :
    let past (z : (rows none).flow.SpaceTime) : (closedLimitStrictPast Q full).SpaceTime :=
      ⟨⟨z.time, z.time.2.1.2.2⟩, z.point⟩
    ∃ B : ℝ, 0 < B ∧ ∃ c : ℝ≥0, 0 < c ∧ ∀ r : ℝ≥0, 0 < r → r < 1 →
      ∀ (T : Set ℝ), MeasurableSet T → T ⊆ Ioo a h →
      (∀ t ∈ T, a ≤ t - 19 * (r : ℝ) ^ 2) →
      ∀ S : ℝ → Set (rows none).flow.regularPart,
        (∀ t ∈ T, ∀ z ∈ S t, (reg none).time z = t →
          z.val ∈ smoothSet corr ∅ hord hNon hCompat) →
        (∀ t ∈ T, ∀ z ∈ S t, (reg none).time z = t →
          past z.val ∈ closedPastPoleCoverWindow Q full p s A) →
        (∀ t ∈ T, ∀ z ∈ S t, (reg none).time z = t →
          ∃ y : ∀ o, (P.poleRows o).flow.SpaceTime,
          y none = closedPastOriginalPoint Q full (past z.val) ∧
          P.comparison.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ ∧
          limsup (fun i => P.rowCurvatureRadius i (y (some i))) atTop < (c * r : ℝ≥0)) →
        (∫⁻ t in T, (reg none).sliceVolume t (S t)) ≤
          ENNReal.ofReal (B * (r : ℝ) ^ 3 * Real.sqrt r) := by
  classical
  intro past
  let d : ℝ≥0 := 5 / 2
  obtain ⟨K, hK, c, hc, count⟩ :=
    P.original_window_power_cover_of_small_row_limsup full p hpole hdim h17 hthree s A d
      (by norm_num [d])
  refine ⟨2 * K * (256 * closedPastCoarseVolumeConstant), ?_, c, hc, ?_⟩
  · exact mul_pos (mul_pos (by norm_num) hK)
      (mul_pos (by norm_num) closedPastCoarseVolumeConstant_pos)
  intro r hr small T meas inside margin S smooth window reps
  let inc : (rows none).flow.SpaceTime → Q.flow.SpaceTime :=
    fun y => (Q.flow.restrictSpaceTimeEquiv inter_subset_right y).val
  let St (t : ℝ) := (reg none).sliceOf (S t) t
  let D := ⋃ t ∈ T, (fun z : (rows none).flow.regularPart => past z.val) '' St t
  obtain ⟨C, card, cover⟩ := count r hr small D (by
    rintro w hw
    obtain ⟨t, ht, z, hz, rfl⟩ := mem_iUnion₂.mp hw
    exact reps t ht z hz.1 hz.2)
  let keep := C.filter (fun c => ∃ t ∈ T, ∃ z ∈ St t, inc z.val ∈ Q.flow.starBall c r)
  have timeMargin (c : keep) : a ≤ (c.val.time : ℝ) - 18 * (r : ℝ) ^ 2 := by
    obtain ⟨t, ht, z, hz, ball⟩ := (Finset.mem_filter.mp c.property).2
    have hi := (time_mem_Icc_of_mem_starBall ball).2
    have eq : ((inc z.val).time : ℝ) = t := hz.2
    rw [eq] at hi
    linarith [margin t ht]
  have card' : (Fintype.card keep : ℝ) ≤ K * (r : ℝ) ^ (-5 / 2 : ℝ) := by
    rw [Fintype.card_coe]
    apply (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
    simpa [d, neg_div] using card
  have bound := P.original_window_spacetime_packing_of_counted_star_cover hab hS htimes
    hdim full hH hr (fun c : keep => c.val) timeMargin card' T meas inside St
    (fun t ht z hz => smooth t ht z hz.1) (by
      intro t ht z hz
      have hzD : past z.val ∈ D := mem_iUnion₂.mpr ⟨t, ht, mem_image_of_mem _ hz⟩
      obtain ⟨c, hc, ball⟩ := mem_iUnion₂.mp
        (cover ⟨past z.val, ⟨hzD, window t ht z hz.1 hz.2⟩, rfl⟩)
      exact ⟨⟨c, Finset.mem_filter.mpr ⟨hc, t, ht, z, hz, ball⟩⟩, ball⟩)
  apply le_trans _ bound
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem meas] with t ht
  exact closedSlice_packing_mono_at_time (reg none) t
    (fun z hz eq => (show z ∈ St t from ⟨hz, eq⟩))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
