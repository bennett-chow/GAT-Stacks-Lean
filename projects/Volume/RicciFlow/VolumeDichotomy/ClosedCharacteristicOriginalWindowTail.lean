/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicSamePointWindowAtlas
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasWindow
import RicciFlow.VolumeDichotomy.ClosedOriginalSubsequenceSmoothLocus

/-! # Honest finite windows on the original strict-past rows -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry Bamler.SmoothFlow
open scoped Topology NNReal Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- One late tail admits the whole prescribed finite window on every actual
original open row. The setting keeps precisely those original poles, slices,
kernels and ambient comparison maps. The strict lower endpoint is justified
using an earlier point in the open window, rather than assumed for early rows. -/
theorem exists_original_strict_past_common_window_tail (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    {a b : ℝ} (hab : a < b) (hb : b ≤ h) :
    ∃ (κ : ℕ → ℕ), ∃ hκ : StrictMono κ,
      let D := P.subsequence κ hκ.tendsto_atTop
      Setting (restrictFamily D.originalOpenPairs (Ioo a b))
        (restrictCorrespondence (P := D.originalOpenPairs) D.originalOpenComparison (Ioo a b))
        ∅ (bamlerHn (Module.finrank ℝ E)) ∧
      ∀ o, (restrictFamily D.originalOpenPairs (Ioo a b) o).times = Ioo a b := by
  obtain ⟨κ, hκ, _, admitted⟩ := P.exists_original_open_window_setting full conc hab hb
  let D := P.subsequence κ hκ.tendsto_atTop
  have room (o : Option ℕ) : Ioo a b ⊆ D.originalOpenTimes o := by
    intro t ht
    cases o with
    | none => exact ht.2.trans_le hb
    | some i =>
      obtain ⟨s, before, later⟩ := exists_between ht.1
      have member := (admitted (some i)).ge ⟨before, later.trans ht.2⟩
      have old := member.2
      change -((D.depth i : ℝ)+1) ≤ s ∧ s ≤ h at old
      exact ⟨old.1.trans_lt later, ht.2.trans_le hb⟩
  refine ⟨κ, hκ, ?_, ?_⟩
  · simpa only [empty_inter] using closedSetting_restrict_open_window
      (D.original_strict_past_setting full conc) a b
  · intro o
    change (D.originalOpenTimes o ∩ Ioo a b) ∩ (D.originalOpenPairs o).times = Ioo a b
    rw [D.originalOpenPairs_times full o, inter_eq_right.mpr (room o)]
    exact inter_eq_left.mpr (room o)

set_option backward.isDefEq.respectTransparency false in
/-- The actual original smooth locus on one honest late tail has one
finite-window comparison atlas through all its prescribed admitted points.
The double-restricted family and correspondence are explicit in the result. -/
theorem exists_same_point_atlas_on_original_strict_past_window (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    {a b : ℝ} (hab : a < b) (hb : b ≤ h) :
    ∃ (κ : ℕ → ℕ), ∃ hκ : StrictMono κ,
      let D := P.subsequence κ hκ.tendsto_atTop
      let R := restrictFamily D.originalOpenPairs (Ioo a b)
      let C := restrictCorrespondence (P := D.originalOpenPairs) D.originalOpenComparison (Ioo a b)
      let Z : Set (R none).flow.SpaceTime := {z |
        (((D.originalOpenPairs none).flow.restrictSpaceTimeEquiv inter_subset_right z).val) ∈
          D.originalOpenSmoothLocus full conc}
      (∀ o, (R o).times = Ioo a b) ∧
      ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∃ (ι : Type) (_ : Countable ι)
        (K : ι → ConvergenceChart (fun o => R (o.map σ)) (C.reindex (Option.map σ)) ∅),
        (∀ z ∈ Z, ∃ i, ∃ y : (K i).lim.Carrier,
          ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
            (K i).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = z) ∧
        (∀ i j, TransitionsTendstoId (K i) (K j)) ∧
        (∀ i j, HeatKernelPairTendsto (K i) (K j)) ∧
        (∀ i, TimewiseTendsto (K i)) ∧ (∀ i, IsOpen (K i).lim.times) := by
  obtain ⟨κ, hκ, _, times⟩ := P.exists_original_strict_past_common_window_tail full conc hab hb
  let D := P.subsequence κ hκ.tendsto_atTop
  let R := restrictFamily D.originalOpenPairs (Ioo a b)
  let C := restrictCorrespondence (P := D.originalOpenPairs) D.originalOpenComparison (Ioo a b)
  let Z : Set (R none).flow.SpaceTime := {z |
    (((D.originalOpenPairs none).flow.restrictSpaceTimeEquiv inter_subset_right z).val) ∈
      D.originalOpenSmoothLocus full conc}
  refine ⟨κ, hκ, times, ?_⟩
  have atlas := closedSmoothPoints_have_same_point_window_atlas
    D.originalOpenPairs D.originalOpenComparison (D.original_strict_past_setting full conc)
    (D.originalOpenPairs_nontrivial full) hab times Z (fun z hz => hz)
  obtain ⟨σ, mono, ι, count, K, cover, trans, kernel, time, op⟩ := atlas
  let L i := closedConvergenceChart_change_retained (K i) (empty_inter (Ioo a b))
  refine ⟨σ, mono, ι, count, L, cover, trans, kernel, ?_, op⟩
  intro i
  exact closedConvergenceChart_change_retained_timewise (K i) (empty_inter (Ioo a b)) (time i)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
