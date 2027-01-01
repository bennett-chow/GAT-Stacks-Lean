/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalPairWindow
import RicciFlow.VolumeDichotomy.ClosedRebasedNativeConvergence
import RicciFlow.VolumeDichotomy.ClosedPresentationPoleRows
import RicciFlow.VolumeDichotomy.ClosedLimitIntrinsic
import RicciFlow.Bamler.MetricFlow.SmoothConvergence

/-! # The smooth-convergence setting on each prescribed interior window

Start on a single late tail on which every source contains the whole
window. Its open time domain has a predecessor and a successor at every
time. The terminal-time condition in the native setting then holds on
the window even when the original comparison only retains the empty set
of times for timewise convergence.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow DifferentialGeometry
open scoped Topology NNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The late closed rows with their original slices, poles and kernels
satisfy the hypotheses of the native atlas theorem on a strict-past open
window. The target and every source cover this same interval. -/
theorem exists_original_open_window_setting (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    {a b : ℝ} (_hab : a < b) (hbh : b ≤ h) :
    ∃ s : ℕ → ℕ, ∃ hs : StrictMono s,
      let D := P.subsequence s hs.tendsto_atTop
      let pairs := restrictFamily D.poleRows (Ioo a b)
      let C := restrictCorrespondence (P := D.poleRows) D.comparison (Ioo a b)
      Setting pairs C ∅ (bamlerHn (Module.finrank ℝ E)) ∧
        ∀ o, (pairs o).times = Ioo a b := by
  have hdepth : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hdepth.eventually (eventually_gt_atTop (-a)))
  let s (i : ℕ) := n + i
  have hs : StrictMono s := fun _ _ hk => Nat.add_lt_add_left hk n
  refine ⟨s, hs, ?_⟩
  let D := P.subsequence s hs.tendsto_atTop
  let J (o : Option ℕ) := o.elim (Iic h) (fun n => (closedPoleSlab (D.depth n) h hh).carrier)
  let W := Ioo a b
  have hW (o : Option ℕ) : W ⊆ J o := by
    cases o with
    | none => exact fun _ ht => ht.2.le.trans hbh
    | some i =>
      intro t ht
      have hd := hn (s i) (Nat.le_add_right n i)
      change -a < (P.depth (s i) : ℝ) at hd
      change -((P.depth (s i) : ℝ) + 1) ≤ t ∧ t ≤ h
      exact ⟨by linarith [ht.1], ht.2.le.trans hbh⟩
  have original (o : Option ℕ) : (D.poleRows o).times = J o := by
    cases o with
    | none => exact full
    | some _ => rfl
  have retained (o : Option ℕ) : J o ∩ W = W := inter_eq_right.mpr (hW o)
  have times (o : Option ℕ) : (restrictFamily D.poleRows W o).times = W := by
    change (J o ∩ W) ∩ (D.poleRows o).times = W
    rw [retained, original]
    exact inter_eq_left.mpr (hW o)
  refine ⟨?_, times⟩
  constructor
  · intro o
    change (J o ∩ W).OrdConnected
    rw [retained]
    exact ordConnected_Ioo
  · intro o
    change J o ∩ W ⊆ (restrictFamily D.poleRows W o).times
    exact fun _ ht => (times o).ge ht.2
  · intro i
    apply IsIntrinsic.isAlmostAlwaysIntrinsic
    intro t
    exact closedPoleHeatPair_intrinsic hh (D.depth i) (D.metric i) (D.ricciFlow i) (D.pole i)
      ⟨t, t.2.2⟩
  · intro o
    apply IsHConcentrated.restrict _ _ inter_subset_right
    cases o with
    | none => exact hH
    | some i => exact (D.row_concentrated_singleton i).1
  · intro o t ht
    obtain ⟨v, hav, hvt⟩ := exists_between ht.2.1
    have hv : v ∈ W := ⟨hav, hvt.trans ht.2.2⟩
    exact ⟨v, ⟨hW o hv, hv⟩, hvt⟩
  · rfl
  · have hc := originalPairWindow_converges (P := D.poleRows) (C := D.comparison) D.converges W
    rw [empty_inter] at hc
    exact hc
  · intro t H
    obtain ⟨v, htv, hvb⟩ := exists_between H.1.2.2
    have hv : v ∈ W := ⟨H.1.2.1.trans htv, hvb⟩
    exact (htv.not_ge (H.2 ⟨hW none hv, hv⟩)).elim

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
