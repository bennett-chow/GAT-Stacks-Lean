/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryAllCenterWindowShell
import RicciFlow.VolumeDichotomy.ClosedSlicePackingFiniteCover
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodSlice

/-! # Ordinary packing cost of counted shells on the same original slice -/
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


/-- Every finite counted parabolic-ball cover of a smooth shell in the original window
bounds its entire slice packing. Intersections across different comparison charts are allowed. -/
theorem original_window_counted_cover_slice_packing
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (t : Ioo a h) {r : ℝ≥0} (hr : 0 < r) {ι : Type v} [Fintype ι]
    (q : ι → Q.flow.SpaceTime) (hmargin : ∀ j, a ≤ ((q j).time : ℝ) - 18 * (r : ℝ) ^ 2)
    {A : ℝ} (count : (Fintype.card ι : ℝ) ≤ A * (r : ℝ) ^ (-5 / 2 : ℝ)) :
    let hb : ∀ j, ((q j).time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Q.times := fun j =>
      full.ge (mem_Iic.mpr ((sub_le_self _ (r ^ 2).coe_nonneg).trans
        (mem_Iic.mp (full.le (q j).time.2))))
    let inc : (rows none).flow.SpaceTime → Q.flow.SpaceTime :=
      fun y => (Q.flow.restrictSpaceTimeEquiv inter_subset_right y).val
    ∀ (S : Set (rows none).flow.regularPart),
      (∀ z ∈ S, (reg none).time z = t → z.val ∈ smoothSet corr ∅ hord hNon hCompat) →
      (∀ z ∈ S, ∃ j, inc z.val ∈ Q.flow.parabolicBall (q j) r (hb j)) →
      (reg none).sliceVolume t S ≤
        ENNReal.ofReal (A * (256 * closedPastCoarseVolumeConstant) * r * Real.sqrt r) := by
  intro hb inc S smooth cover
  let O (j : ι) : Set (rows none).flow.regularPart :=
    {y | inc y.val ∈ Q.flow.parabolicBall (q j) r (hb j)}
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hD := closedPastCoarseVolumeConstant_pos
  refine closedSlice_packing_le_of_counted_open_balls (reg none) t S O
    (fun x hx => mem_iUnion.mpr (cover x hx)) ?_ hr' (by positivity) count ?_
  · rintro _ ⟨φ, rfl⟩ ht j
    let s : Q.times := ⟨t, full.ge (mem_Iic.mpr t.property.2.le)⟩
    have hopen := Q.flow.isOpen_parabolicNeighborhood_slice (q j) r (r ^ 2) (r ^ 2) (hb j) s
    exact hopen.preimage (φ.continuous_slice_of_lipschitz ⟨t, ht.1⟩)
  · intro j
    have bnd := P.original_window_arbitrary_ball_sliceVolume_le hab hS htimes hdim full hH
      (q j) hr (hmargin j) t (S ∩ O j) (fun z hz => smooth z hz.1) inter_subset_right
    convert bnd using 1
    congr 1
    push_cast
    ring

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
