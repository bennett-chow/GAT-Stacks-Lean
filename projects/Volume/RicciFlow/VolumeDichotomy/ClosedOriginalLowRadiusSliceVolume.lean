/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCountedStarPacking
import RicciFlow.VolumeDichotomy.ClosedOriginalLowRadiusLimitCover

/-! # Ordinary packing of the original small-curvature-radius locus on a slice -/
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

/-- On a fixed terminal window, the set observed at each admissible earlier time has
ordinary volume of order r^(3/2) when its original representatives have radius limsup
less than c*r. Both constants are fixed before the observation scale, time and set. -/
theorem original_window_slice_volume_of_small_row_limsup
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h) (A : ℝ≥0) :
    let past (z : (rows none).flow.SpaceTime) : (closedLimitStrictPast Q full).SpaceTime :=
      ⟨⟨z.time, z.time.2.1.2.2⟩, z.point⟩
    ∃ B : ℝ, 0 < B ∧ ∃ c : ℝ≥0, 0 < c ∧ ∀ r : ℝ≥0, 0 < r → r < 1 →
      ∀ (t : Ioo a h), a ≤ (t : ℝ) - 19 * (r : ℝ) ^ 2 →
      ∀ S : Set (rows none).flow.regularPart,
        (∀ z ∈ S, (reg none).time z = t → z.val ∈ smoothSet corr ∅ hord hNon hCompat) →
        (∀ z ∈ S, (reg none).time z = t → past z.val ∈ closedPastPoleCoverWindow Q full p s A) →
        (∀ z ∈ S, (reg none).time z = t → ∃ y : ∀ o, (P.poleRows o).flow.SpaceTime,
          y none = closedPastOriginalPoint Q full (past z.val) ∧
          P.comparison.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ ∧
          limsup (fun i => P.rowCurvatureRadius i (y (some i))) atTop < (c * r : ℝ≥0)) →
        (reg none).sliceVolume t S ≤ ENNReal.ofReal (B * r * Real.sqrt r) := by
  intro past
  let d : ℝ≥0 := 5 / 2
  obtain ⟨K, hK, c, hc, count⟩ :=
    P.original_window_power_cover_of_small_row_limsup full p hpole hdim h17 hthree s A d
      (by norm_num [d])
  refine ⟨K * (256 * closedPastCoarseVolumeConstant), ?_, c, hc, ?_⟩
  · exact mul_pos hK (mul_pos (by norm_num) closedPastCoarseVolumeConstant_pos)
  intro r hr small t margin S smooth window reps
  let D := (fun z : (rows none).flow.regularPart => past z.val) '' (reg none).sliceOf S t
  obtain ⟨C, card, cover⟩ := count r hr small D (by
    rintro w ⟨z, hz, rfl⟩
    exact reps z hz.1 hz.2)
  apply P.original_window_slice_packing_of_counted_star_cover hab hS htimes hdim full hH t hr
    margin C (by simpa [d, neg_div] using card) S smooth
  intro z hz ht
  exact cover ⟨past z.val, ⟨⟨z, ⟨hz, ht⟩, rfl⟩, window z hz ht⟩, rfl⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
