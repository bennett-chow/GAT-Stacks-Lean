/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalSliceCountedPacking
import RicciFlow.Bamler.MetricFlow.StarDimension

/-! # Counting the balls that meet the physical earlier slice -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- Comparison of the packing volumes needs inclusion only at the sampled time. -/
theorem closedSlice_packing_mono_at_time {I : Set ℝ} {X : Type u} [TopologicalSpace X]
    (M : RicciFlowSpacetime I X) (t : ℝ) {S T : Set X}
    (includeAt : ∀ x ∈ S, M.time x = t → x ∈ T) : M.sliceVolume t S ≤ M.sliceVolume t T := by
  refine iSup_le fun k => iSup_le fun φ => iSup_le fun hφ => iSup_le fun ht =>
    iSup_le fun U => iSup_le fun hU => iSup_le fun inc => iSup_le fun dis => ?_
  have clipped (i : Fin k) : M.chartSliceImage (φ i) t (U i) ⊆ T := by
    intro x hx
    apply includeAt x (inc i hx)
    obtain ⟨y, _, hy, rfl⟩ := hx
    exact M.time_chart_apply _ _
  exact le_iSup_of_le k (le_iSup_of_le φ (le_iSup_of_le hφ (le_iSup_of_le ht
    (le_iSup_of_le U (le_iSup_of_le hU (le_iSup_of_le clipped (le_iSup_of_le dis le_rfl)))))))

end RicciFlow.VolumeDichotomy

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



/-- A time margin on the observed slice suffices for arbitrary full-flow covering centers.
Only centers meeting this slice are retained, with the same radius and cardinal bound. -/
theorem original_window_slice_packing_of_counted_star_cover
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (t : Ioo a h) {r : ℝ≥0} (hr : 0 < r) (margin : a ≤ (t : ℝ) - 19 * (r : ℝ) ^ 2)
    (C : Finset Q.flow.SpaceTime) {A : ℝ} (count : (C.card : ℝ) ≤ A * (r : ℝ) ^ (-5 / 2 : ℝ)) :
    let inc : (rows none).flow.SpaceTime → Q.flow.SpaceTime :=
      fun y => (Q.flow.restrictSpaceTimeEquiv inter_subset_right y).val
    ∀ (S : Set (rows none).flow.regularPart),
      (∀ z ∈ S, (reg none).time z = t → z.val ∈ smoothSet corr ∅ hord hNon hCompat) →
      (∀ z ∈ S, (reg none).time z = t → inc z.val ∈ ⋃ c ∈ C, Q.flow.starBall c r) →
      (reg none).sliceVolume t S ≤
        ENNReal.ofReal (A * (256 * closedPastCoarseVolumeConstant) * r * Real.sqrt r) := by
  classical
  intro inc S smooth cover
  let T := (reg none).sliceOf S t
  let keep := C.filter (fun c => ∃ z ∈ T, inc z.val ∈ Q.flow.starBall c r)
  let hb (c : Q.flow.SpaceTime) : (c.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Q.times :=
    full.ge (mem_Iic.mpr ((sub_le_self _ (r ^ 2).coe_nonneg).trans
      (mem_Iic.mp (full.le c.time.2))))
  have timeMargin (c : keep) : a ≤ (c.val.time : ℝ) - 18 * (r : ℝ) ^ 2 := by
    obtain ⟨z, hz, ball⟩ := (Finset.mem_filter.mp c.property).2
    rw [starBall_eq_parabolicBall (hb c.val)] at ball
    have hi : ((inc z.val).time : ℝ) ≤ (c.val.time : ℝ) + (r ^ 2 : ℝ≥0) := ball.choose_spec.1
    have eq : ((inc z.val).time : ℝ) = t := hz.2
    rw [eq] at hi
    push_cast at hi
    linarith
  have card : (Fintype.card keep : ℝ) ≤ A * (r : ℝ) ^ (-5 / 2 : ℝ) := by
    rw [Fintype.card_coe]
    exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans count
  have restrictSlice := closedSlice_packing_mono_at_time (reg none) t
    (fun z hz ht => (show z ∈ T from ⟨hz, ht⟩))
  apply restrictSlice.trans
  apply P.original_window_counted_cover_slice_packing hab hS htimes hdim full hH t hr
    (fun c : keep => c.val) timeMargin card T (fun z hz => smooth z hz.1)
  intro z hz
  obtain ⟨c, hc, ball⟩ := mem_iUnion₂.mp (cover z hz.1 hz.2)
  refine ⟨⟨c, Finset.mem_filter.mpr ⟨hc, z, hz, ball⟩⟩, ?_⟩
  exact (starBall_eq_parabolicBall (hb c)) ▸ ball

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
