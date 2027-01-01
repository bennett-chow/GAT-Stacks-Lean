/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicWindowSmoothWitness
import RicciFlow.VolumeDichotomy.ClosedOriginalPairWindow
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAtlas

/-! # One finite-window atlas at prescribed original smooth points -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy

-- The pinned upstream restriction lemma is in an unselected sibling module.
-- Keep this small proof local without changing the project's module selection.
private theorem almostAlwaysIntrinsic_restrict {I : Set ℝ} {F : MetricFlow.{u} I}
    (h : F.IsAlmostAlwaysIntrinsic) {K : Set ℝ} (hKI : K ⊆ I) :
    (F.restrict hKI).IsAlmostAlwaysIntrinsic := by
  apply MeasureTheory.measure_mono_null
    (t := Subtype.val '' {t : I | ¬ F.IsIntrinsicAt t}) _ h
  rintro t ⟨s, hs, rfl⟩
  exact ⟨⟨s, hKI s.property⟩, hs, rfl⟩

/-- Changing an equal retained-time set preserves all chart data literally.
Only the corresponding convergence proof is transported. -/
def closedConvergenceChart_change_retained {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A J J' : Set ℝ}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}
    (K : ConvergenceChart P C J) (equal : J = J') : ConvergenceChart P C J' where
  lim := K.lim
  chart := K.chart
  toCarrier := K.toCarrier
  eventually_embedding := K.eventually_embedding
  metric_tendsto := K.metric_tendsto
  converges_iff κ mono := equal ▸ K.converges_iff κ mono
  conjugate_tendsto := K.conjugate_tendsto

/-- The timewise comparison is retained when only an equal retained set is renamed. -/
theorem closedConvergenceChart_change_retained_timewise {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A J J' : Set ℝ}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}
    (K : ConvergenceChart P C J) (equal : J = J') (time : TimewiseTendsto K) :
    TimewiseTendsto (closedConvergenceChart_change_retained K equal) := by
  subst J'
  exact time

/-- An open interval restriction retains the same original rows, comparison
embeddings and kernels in the native convergence setting. Empty early rows
are allowed here; nontrivial source windows are supplied separately. -/
theorem closedSetting_restrict_open_window {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A} {H : ℝ≥0}
    (hS : Setting P C J H) (a b : ℝ) :
    Setting (restrictFamily P (Ioo a b)) (restrictCorrespondence (P := P) C (Ioo a b))
      (J ∩ Ioo a b) H := by
  refine {
    ordConnected := fun o => (hS.ordConnected o).inter ordConnected_Ioo
    fullyDefined := fun o t ht => ⟨ht, hS.fullyDefined o ht.1⟩
    almostAlwaysIntrinsic := fun n =>
      almostAlwaysIntrinsic_restrict (hS.almostAlwaysIntrinsic n) inter_subset_right
    hConcentrated := fun o =>
      IsHConcentrated.restrict _ (hS.hConcentrated o) inter_subset_right
    leftOpen := ?_
    ambient := by rw [hS.ambient]
    converges := originalPairWindow_converges hS.converges (Ioo a b)
    terminal := ?_ }
  · intro o t ht
    obtain ⟨p, hp, hpt⟩ := hS.leftOpen o t ht.1
    obtain ⟨s, hs, hst⟩ := exists_between (max_lt hpt ht.2.1)
    have member : s ∈ I o := (hS.ordConnected o).out hp ht.1
      ⟨((le_max_left p a).trans hs.le), hst.le⟩
    exact ⟨s, ⟨member, (le_max_right p a).trans_lt hs, hst.trans ht.2.2⟩, hst⟩
  · intro tm htm
    have old : IsGreatest (I none) tm := by
      refine ⟨htm.1.1, fun x hx => ?_⟩
      by_contra hn
      have future : tm < x := lt_of_not_ge hn
      obtain ⟨s, hts, hsm⟩ := exists_between (lt_min future htm.1.2.2)
      have member : s ∈ I none := (hS.ordConnected none).out htm.1.1 hx
        ⟨hts.le, (hsm.trans_le (min_le_left _ _)).le⟩
      exact (not_le_of_gt hts) (htm.2
        ⟨member, htm.1.2.1.trans hts, hsm.trans_le (min_le_right _ _)⟩)
    obtain ⟨retained, intrinsic⟩ := hS.terminal tm old
    exact ⟨⟨retained, htm.1.2⟩, fun o ht => intrinsic o ht.2⟩

/-- After actual common-window admission (obtained on a late tail), all the
prescribed original smooth points are covered on one subsequence by the same
finite-window comparison atlas. Its transitions and two-point heat comparisons
are retained. No all-early-row window assertion is inferred. -/
theorem closedSmoothPoints_have_same_point_window_atlas {I : Option ℕ → Set ℝ}
    (P : ∀ o, MetricFlowPair.{u} (I o)) {A J : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A) {H : ℝ≥0}
    (hS : Setting P C J H) (hIn : ∀ o, (P o).times.Nontrivial)
    {a b : ℝ} (hab : a < b)
    (times : ∀ o, (restrictFamily P (Ioo a b) o).times = Ioo a b)
    (Z : Set (restrictFamily P (Ioo a b) none).flow.SpaceTime)
    (smooth : ∀ z ∈ Z, IsSmoothAt C J hS.ordConnected_times hIn hS.regularPartsCompatible'
      (((P none).flow.restrictSpaceTimeEquiv inter_subset_right z).val)) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∃ (ι : Type) (_ : Countable ι)
      (K : ι → ConvergenceChart (fun o => restrictFamily P (Ioo a b) (o.map σ))
        ((restrictCorrespondence (P := P) C (Ioo a b)).reindex (Option.map σ))
        (J ∩ Ioo a b)),
      (∀ z ∈ Z, ∃ i, ∃ y : (K i).lim.Carrier,
        ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
          (K i).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = z) ∧
      (∀ i j, TransitionsTendstoId (K i) (K j)) ∧
      (∀ i j, HeatKernelPairTendsto (K i) (K j)) ∧
      (∀ i, TimewiseTendsto (K i)) ∧ (∀ i, IsOpen (K i).lim.times) := by
  let hS' := closedSetting_restrict_open_window hS a b
  let ord := hS'.ordConnected_times
  have non (o : Option ℕ) : (restrictFamily P (Ioo a b) o).times.Nontrivial := by
    rw [times]
    exact (Ioo_infinite hab).nontrivial
  let comp := hS'.regularPartsCompatible'
  have openTimes o : IsOpen (restrictFamily P (Ioo a b) o).times :=
    (times o).symm ▸ isOpen_Ioo
  have next (z : (restrictFamily P (Ioo a b) none).flow.SpaceTime) :
      ∃ s ∈ I none ∩ Ioo a b, (z.time : ℝ) < s := by
    have band := (times none).le z.time.property
    obtain ⟨s, later, below⟩ := exists_between band.2
    have actual := (times none).ge ⟨band.1.trans later, below⟩
    exact ⟨s, (restrictFamily P (Ioo a b) none).subset actual, later⟩
  have retained (z : (restrictFamily P (Ioo a b) none).flow.SpaceTime) (hz : z ∈ Z) :
      IsSmoothAt (restrictCorrespondence (P := P) C (Ioo a b)) (J ∩ Ioo a b)
        ord non comp z := by
    obtain ⟨s, hs, later⟩ := next z
    exact closedSmoothAt_restrict_open_window P C hS hS.ordConnected_times hIn
      hS.regularPartsCompatible' ord non comp openTimes z ⟨s, hs.1, later⟩ (smooth z hz)
  obtain ⟨σ, mono, ι, count, K, cover, _, trans, kernel, time, op⟩ :=
    thm921_atlas_of_setting_isOpen hS' ord non comp id strictMono_id
  refine ⟨σ, mono, ι, count, K, ?_, trans, kernel, time, op⟩
  intro z hz
  have member : z ∈ ⋃ i, range (K i).lim.toSpaceTime := by
    rw [cover]
    exact ⟨retained z hz, next z⟩
  obtain ⟨i, ⟨⟨y, t⟩, hit⟩⟩ := mem_iUnion.mp member
  have clock : (t : ℝ) = z.time :=
    congrArg (fun q : (restrictFamily P (Ioo a b) none).flow.SpaceTime => (q.time : ℝ)) hit
  have admitted : (z.time : ℝ) ∈ (K i).lim.times := clock ▸ t.property
  have equal : (⟨(z.time : ℝ), admitted⟩ : (K i).lim.times) = t := Subtype.ext clock.symm
  refine ⟨i, y, (op i).interior_eq.symm ▸ admitted, ?_⟩
  exact (congrArg (fun q => (K i).lim.toSpaceTime (y, q)) equal).trans hit

end RicciFlow.VolumeDichotomy
