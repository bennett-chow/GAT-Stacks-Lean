/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryShellCover
import RicciFlow.VolumeDichotomy.ClosedOriginalLimitTerminalVolume

/-! # Arbitrary and terminal cover centers on one original comparison window

Earlier actual H-centers put every covering ball into the SAME prescribed
open window. No separate subsequence/Setting is chosen for each ball. The
coarse per-ball coefficient is (4r)^4, including terminal centers, and the
finite-cover fourth-dimensional coefficient is therefore 256.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy.Closing

/-- Every original center, including a terminal one, has an actual earlier
H-center with the uniform enlarged-base margin needed by volume transfer. -/
theorem splittingTrajectory_exists_earlier_center_with_margin
    {h : ℝ} (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h)
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H) (x : Q.flow.SpaceTime)
    {r : ℝ≥0} (hr : 0 < r) :
    let hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Q.times :=
      full.ge (mem_Iic.mpr ((sub_le_self _ (r ^ 2).coe_nonneg).trans
        (mem_Iic.mp (full.le x.time.2))))
    ∃ s : Q.times, ∃ hst : s < x.time, ∃ z : Q.flow.Slice s,
      (x.time : ℝ) - 18 * (r : ℝ) ^ 2 < (s : ℝ) - ((4 * r) ^ 2 : ℝ≥0) ∧
      Q.flow.IsHCenter H s x.time hst.le x.point z ∧
      (⟨s, z⟩ : Q.flow.SpaceTime) ∈ Q.flow.parabolicBall x r hb := by
  intro hb
  have hrreal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hxh : (x.time : ℝ) ≤ h := mem_Iic.mp (full.le x.time.2)
  let lag : ℝ := (r : ℝ) ^ 2 / (4 * ((H : ℝ) + 1))
  have hd : 0 < 4 * ((H : ℝ) + 1) := by positivity
  have hlag : 0 < lag := div_pos (sq_pos_of_pos hrreal) hd
  have heq : 4 * ((H : ℝ) + 1) * lag = (r : ℝ) ^ 2 := by
    dsimp only [lag]
    field_simp
  have hHlag : 0 ≤ (H : ℝ) * lag := mul_nonneg H.coe_nonneg hlag.le
  have hsmallLag : lag < (r : ℝ) ^ 2 := by nlinarith
  have hsmallProd : (H : ℝ) * lag < (r : ℝ) ^ 2 := by nlinarith
  let s : Q.times := ⟨(x.time : ℝ) - lag,
    full.ge (mem_Iic.mpr ((sub_le_self _ hlag.le).trans hxh))⟩
  have hst : s < x.time := by change (x.time : ℝ) - lag < x.time; linarith
  have hbs : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ s := by
    change (x.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ (x.time : ℝ) - lag
    push_cast
    linarith
  have hbudget : (H : ℝ) * ((x.time : ℝ) - s) < (r : ℝ) ^ 2 := by
    change (H : ℝ) * ((x.time : ℝ) - ((x.time : ℝ) - lag)) < (r : ℝ) ^ 2
    simpa only [sub_sub_cancel] using hsmallProd
  obtain ⟨z, hz, hm⟩ := exists_hCenter_mem_parabolicBall_of_short_time Q.flow hH x hr hb s hbs
    hst.le hbudget
  refine ⟨s, hst, z, ?_, hz, hm⟩
  change (x.time : ℝ) - 18 * (r : ℝ) ^ 2 <
    (x.time : ℝ) - lag - ((4 * r) ^ 2 : ℝ≥0)
  push_cast
  nlinarith

end RicciFlow.VolumeDichotomy.Closing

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

/-- One fixed original Setting bounds every original ball, including terminal
centers, after actual H-center recentering. The same smooth locus is retained. -/
theorem original_window_arbitrary_ball_sliceVolume_le
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (x : Q.flow.SpaceTime) {r : ℝ≥0} (hr : 0 < r)
    (hmargin : a ≤ (x.time : ℝ) - 18 * (r : ℝ) ^ 2) :
    let hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Q.times :=
      full.ge (mem_Iic.mpr ((sub_le_self _ (r ^ 2).coe_nonneg).trans
        (mem_Iic.mp (full.le x.time.2))))
    let inc : (rows none).flow.SpaceTime → Q.flow.SpaceTime :=
      fun y => (Q.flow.restrictSpaceTimeEquiv inter_subset_right y).val
    ∀ t : Ioo a h, ∀ S : Set (rows none).flow.regularPart,
      (∀ z ∈ S, (reg none).time z = t → z.val ∈ smoothSet corr ∅ hord hNon hCompat) →
      S ⊆ ((↑) : (rows none).flow.regularPart → (rows none).flow.SpaceTime) ⁻¹'
        (inc ⁻¹' Q.flow.parabolicBall x r hb) →
      (reg none).sliceVolume t S ≤
        ENNReal.ofReal (closedPastCoarseVolumeConstant * ((4 * r : ℝ≥0) : ℝ) ^ 4) := by
  intro hb inc t S hsm hmem
  obtain ⟨s, hst, z, hmarg, _hz, hm⟩ :=
    splittingTrajectory_exists_earlier_center_with_margin Q full hH x hr
  have hsh : (s : ℝ) < h :=
    (show (s : ℝ) < (x.time : ℝ) from hst).trans_le (mem_Iic.mp (full.le x.time.2))
  have hsW : (s : ℝ) ∈ Ioo a h :=
    ⟨by nlinarith [((4 * r) ^ 2).coe_nonneg], hsh⟩
  let zW : (rows none).flow.SpaceTime := ⟨⟨s, (htimes none).ge hsW⟩, z⟩
  have hbase (k : ℝ≥0) (hk : k ≤ 4 * r) :
      (zW.time : ℝ) - (k ^ 2 : ℝ≥0) ∈ (rows none).times := by
    apply (htimes none).ge
    have hsq : (k : ℝ) ^ 2 ≤ (4 * (r : ℝ)) ^ 2 := by
      exact_mod_cast pow_le_pow_left₀ (show 0 ≤ k from bot_le) hk 2
    refine ⟨?_, (sub_le_self _ (k ^ 2).coe_nonneg).trans_lt hsh⟩
    dsimp only [zW]
    push_cast at hmarg ⊢
    nlinarith
  have hb₂ := hbase (2 * r) (by nlinarith)
  have hb₄ := hbase (4 * r) le_rfl
  have hfour : 2 * (2 * r) = 4 * r := by ring
  have hb₄' : (zW.time : ℝ) - ((2 * (2 * r)) ^ 2 : ℝ≥0) ∈ (rows none).times := by
    simpa only [hfour] using hb₄
  rw [← hfour]
  apply P.original_window_smooth_sliceVolume_le hdim hab le_rfl hS htimes zW t
    (show 0 < 2 * r by positivity) hb₂ hb₄' S hsm
  intro y hy
  apply (mem_parabolicBall_restrict_iff Q.flow inter_subset_right zW y.val
    (2 * r) hb₂).mpr
  exact Q.flow.parabolicBall_subset_reverse ⟨s, z⟩ x r hb
    (inter_subset_right hb₂) hm (hmem hy)

/-- The actual all-center original-window shell estimate. A single Setting
precedes every covering center, and the geometric cover/count remains explicit. -/
theorem original_window_all_center_chart_shell_volume_le_of_finite_cover
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (t : Ioo a h) {r : ℝ≥0} (hr : 0 < r) {ι : Type v} [Fintype ι]
    (q : ι → Q.flow.SpaceTime)
    (hmargin : ∀ j, a ≤ ((q j).time : ℝ) - 18 * (r : ℝ) ^ 2) :
    let hb : ∀ j, ((q j).time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Q.times := fun j =>
      full.ge (mem_Iic.mpr ((sub_le_self _ (r ^ 2).coe_nonneg).trans
        (mem_Iic.mp (full.le (q j).time.2))))
    let inc : (rows none).flow.SpaceTime → Q.flow.SpaceTime :=
      fun y => (Q.flow.restrictSpaceTimeEquiv inter_subset_right y).val
    ∀ {φ : SpacetimeChart (rows none).times (rows none).flow.regularPart (reg none).time},
    φ ∈ (reg none).atlas → (t : ℝ) ∈ φ.times →
    ∀ (U : Set φ.Carrier) (W : ι → Set φ.Carrier), (∀ j, IsOpen (W j)) →
      U ⊆ ⋃ j, W j →
      (∀ j, ∀ z ∈ (reg none).chartSliceImage φ t (W j),
        (reg none).time z = t → z.val ∈ smoothSet corr ∅ hord hNon hCompat) →
      (∀ j, (reg none).chartSliceImage φ t (W j) ⊆
        ((↑) : (rows none).flow.regularPart → (rows none).flow.SpaceTime) ⁻¹'
          (inc ⁻¹' Q.flow.parabolicBall (q j) r (hb j))) →
      ∀ {A ε : ℝ}, 0 ≤ A → (Fintype.card ι : ℝ) ≤ A * (r : ℝ) ^ (-2 - ε) →
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).real U ≤
        256 * closedPastCoarseVolumeConstant * A * (r : ℝ) ^ (2 - ε) ∧
        riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) U < ⊤ := by
  intro hb inc φ hφ ht U W hW hcover hsm hmem A ε hA hcard
  have hrreal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hD := closedPastCoarseVolumeConstant_pos
  have hvol (j : ι) : (reg none).sliceVolume t
      ((reg none).chartSliceImage φ t (W j)) ≤
      ENNReal.ofReal ((16 * closedPastCoarseVolumeConstant) * (2 * (r : ℝ)) ^ 4) := by
    have hj := P.original_window_arbitrary_ball_sliceVolume_le hab hS htimes hdim full hH
      (q j) hr (hmargin j) t ((reg none).chartSliceImage φ t (W j)) (hsm j) (hmem j)
    convert hj using 1
    congr 1
    push_cast
    ring
  have hbound := splittingTrajectory_chart_shell_volume_le (reg none) hφ ht U W hW hcover
    (fun j => (reg none).chartSliceImage φ t (W j)) (fun _ => subset_rfl)
    (by positivity : 0 ≤ 16 * closedPastCoarseVolumeConstant) hrreal hvol hcard
  have he : 16 * (16 * closedPastCoarseVolumeConstant) * A * (r : ℝ) ^ (2 - ε) =
      256 * closedPastCoarseVolumeConstant * A * (r : ℝ) ^ (2 - ε) := by ring
  rw [he] at hbound
  have hn : 0 ≤ 256 * closedPastCoarseVolumeConstant * A * (r : ℝ) ^ (2 - ε) := by
    positivity
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal hn] at hreal
  exact ⟨hreal, hbound.trans_lt ENNReal.ofReal_lt_top⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
