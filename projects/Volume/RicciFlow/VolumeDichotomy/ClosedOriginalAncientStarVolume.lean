/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.StarDimension
import RicciFlow.VolumeDichotomy.ClosedOriginalSubsequenceSmoothLocus
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryAllCenterWindowShell

/-! # Ordinary star-ball volume directly on the original ancient atlas

At a strict-past center the native convergence theorem supplies representatives
at the exact center time eventually. At any observation time the closed rows
eventually admit both that slice and the entire enlarged backward interval.
An earlier H-center handles a covering ball centered at the terminal pole.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
  (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))

/-- An arbitrary open-past parabolic ball bounds the original smooth packing at
every strict-past observation time. The coefficient is uniform over both choices. -/
theorem original_ancient_interior_ball_sliceVolume_le (hdim : Module.finrank ℝ E = 4)
    (q : (P.originalOpenPairs none).flow.SpaceTime) (t : Iio h) (r : ℝ≥0) (hr : 0 < r) :
    let F := (P.originalOpenPairs none).flow
    let hS := P.original_strict_past_setting full hH
    let reg := regularSpacetime (P := P.originalOpenPairs) hS.ordConnected_times
      (P.originalOpenPairs_nontrivial full) hS.regularPartsCompatible'
    let base (k : ℝ≥0) : (q.time : ℝ) - (k ^ 2 : ℝ≥0) ∈ (P.originalOpenPairs none).times :=
      (P.originalOpenPairs_times full none).ge
        ((sub_le_self _ (k ^ 2).coe_nonneg).trans_lt q.time.2.1)
    ∀ S : Set F.regularPart,
      (∀ z ∈ S, (reg none).time z = t → z.val ∈ P.originalOpenSmoothLocus full hH) →
      S ⊆ ((↑) : F.regularPart → F.SpaceTime) ⁻¹' F.parabolicBall q r (base r) →
      (reg none).sliceVolume t S ≤
        ENNReal.ofReal (closedPastCoarseVolumeConstant * ((2 * r : ℝ≥0) : ℝ) ^ 4) := by
  intro F hS reg base S hsm hmem
  obtain ⟨x, eq, hx, times⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun i => hS.fullyDefined (some i))
    (fun i => (P.originalOpenPairs_nontrivial full (some i)).nonempty) hS.hConcentrated q
  subst q
  obtain ⟨t', htt', ht'h⟩ := exists_between (show (t : ℝ) < h from t.property)
  have top : ∃ s ∈ (P.originalOpenPairs none).times, (t : ℝ) < s :=
    ⟨t', (P.originalOpenPairs_times full none).ge ht'h, htt'⟩
  have wider : r < 2 * r := by nlinarith
  have longer : r ^ 2 < (2 * r) ^ 2 := by nlinarith [sq_pos_of_pos hr]
  apply sliceVolume_le_of_eventually_parabolicNeighborhood_sliceVolume_le hS x hx top
    wider longer longer (base r) (base (2*r)) hsm hmem
  let R := 2 * r
  let q₀ : ℝ := (x none).time
  have deep : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  filter_upwards [times, deep.eventually (eventually_gt_atTop (-(t : ℝ))),
    deep.eventually (eventually_gt_atTop (2 * (R : ℝ)^2 - q₀))] with i eq htdeep hqdeep
  have hti : -((P.depth i : ℝ) + 1) < (t : ℝ) := by linarith
  have hbuf : -((P.depth i : ℝ) + 1) ≤ ((x (some i)).time : ℝ) - 2 * (R : ℝ)^2 := by
    rw [eq]
    dsimp only [q₀] at hqdeep
    linarith
  have hbase : ((x (some i)).time : ℝ) - (R^2 : ℝ≥0) ∈ (P.originalOpenPairs (some i)).times := by
    apply (P.originalOpenPairs_times full (some i)).ge
    change -((P.depth i : ℝ) + 1) < _ ∧ _ < h
    constructor
    · rw [eq, NNReal.coe_pow]
      dsimp only [q₀] at hqdeep
      linarith [sq_nonneg (R : ℝ)]
    · exact (sub_le_self _ (R^2).coe_nonneg).trans_lt (x (some i)).time.2.1.2
  refine ⟨hbase, ?_⟩
  have hopen : IsOpen (P.originalOpenPairs (some i)).times := by
    rw [P.originalOpenPairs_times full]; exact isOpen_Ioo
  have left (s : (P.originalOpenPairs (some i)).times) :
      IsLeftAccumulationTime (P.originalOpenPairs (some i)).times s := by
    apply isLeftAccumulationTime_of_ordConnected (hS.ordConnected_times (some i)) s
    obtain ⟨v, hv, hvs⟩ := exists_between (show -((P.depth i : ℝ) + 1) < s.val from s.2.1.1)
    exact ⟨⟨v, (P.originalOpenPairs_times full (some i)).ge ⟨hv, hvs.trans s.2.1.2⟩⟩, hvs⟩
  let ti : (P.originalOpenPairs (some i)).times :=
    ⟨t, (P.originalOpenPairs_times full (some i)).ge ⟨hti, t.property⟩⟩
  exact originalWindow_regular_sliceVolume_parabolicBall_le hh (P.depth i) (P.metric i)
    (P.ricciFlow i) (P.pole i) hdim inter_subset_right hopen
    (hS.ordConnected_times (some i)) (P.originalOpenPairs_nontrivial full (some i)) left ti
    t.property hti (hS.regularPartsCompatible' (some i)) (x (some i)) R (by dsimp [R]; positivity)
    hbase hbuf

/-- The same ancient smooth locus handles every center of the full flow,
including its terminal slice. There is no lower cutoff on the observation time. -/
theorem original_ancient_all_center_ball_sliceVolume_le (hdim : Module.finrank ℝ E = 4)
    (x : Q.flow.SpaceTime) (t : Iio h) (r : ℝ≥0) (hr : 0 < r) :
    let F := (P.originalOpenPairs none).flow
    let hS := P.original_strict_past_setting full hH
    let reg := regularSpacetime (P := P.originalOpenPairs) hS.ordConnected_times
      (P.originalOpenPairs_nontrivial full) hS.regularPartsCompatible'
    ∀ S : Set F.regularPart,
      (∀ z ∈ S, (reg none).time z = t → z.val ∈ P.originalOpenSmoothLocus full hH) →
      S ⊆ {z | (Q.flow.restrictSpaceTimeEquiv inter_subset_right z.val).val ∈ Q.flow.starBall x r} →
      (reg none).sliceVolume t S ≤
        ENNReal.ofReal (closedPastCoarseVolumeConstant * ((4 * r : ℝ≥0) : ℝ) ^ 4) := by
  intro F hS reg S hsm cover
  have hb : (x.time : ℝ) - (r^2 : ℝ≥0) ∈ Q.times := full.ge
    (mem_Iic.mpr ((sub_le_self _ (r^2).coe_nonneg).trans (mem_Iic.mp (full.le x.time.2))))
  obtain ⟨s, hs, z, _, _, hz⟩ := Closing.splittingTrajectory_exists_earlier_center_with_margin
    Q full hH x hr
  have hsh : (s : ℝ) < h := (show (s : ℝ) < x.time from hs).trans_le (mem_Iic.mp (full.le x.time.2))
  let center : F.SpaceTime := ⟨⟨s, hsh, s.2⟩, z⟩
  have twice : 2 * (2 * r) = 4 * r := by ring
  rw [← twice]
  apply P.original_ancient_interior_ball_sliceVolume_le full hH hdim center t (2*r)
    (by positivity) S hsm
  intro y hy
  have base : (center.time : ℝ) - ((2*r)^2 : ℝ≥0) ∈ (P.originalOpenPairs none).times :=
    (P.originalOpenPairs_times full none).ge ((sub_le_self _ ((2*r)^2).coe_nonneg).trans_lt hsh)
  apply (mem_parabolicBall_restrict_iff Q.flow inter_subset_right center y.val (2*r) base).mpr
  apply Q.flow.parabolicBall_subset_reverse ⟨s,z⟩ x r hb (inter_subset_right base) hz
  have member := cover hy
  rwa [starBall_eq_parabolicBall hb] at member

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
