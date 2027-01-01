/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicCountedSliceBand

/-! # Ordinary spacetime packing from the actual original parabolic balls

One finite cover is fixed for the whole observation band. The native time
support and physical slice-volume estimate are used before time integration.
The original comparison, regular spacetime, radius and ball centers are kept.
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



/-- The same actual original finite parabolic cover controls the ordinary
time-integrated packing by2 A D r³sqrt(r), with D the proved physical coarse
ball-volume constant. No spacetime shell-volume hypothesis is substituted. -/
theorem original_window_spacetime_packing_of_counted_star_cover
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    {r : ℝ≥0} (hr : 0 < r) {ι : Type v} [Fintype ι]
    (q : ι → Q.flow.SpaceTime)
    (hmargin : ∀ j, a ≤ ((q j).time : ℝ) - 18 * (r : ℝ) ^ 2)
    {A : ℝ} (count : (Fintype.card ι : ℝ) ≤ A * (r : ℝ) ^ (-5 / 2 : ℝ))
    (T : Set ℝ) (meas : MeasurableSet T) (inside : T ⊆ Ioo a h) :
    let inc : (rows none).flow.SpaceTime → Q.flow.SpaceTime :=
      fun y => (Q.flow.restrictSpaceTimeEquiv inter_subset_right y).val
    ∀ S : ℝ → Set (rows none).flow.regularPart,
      (∀ t ∈ T, ∀ z ∈ S t, (reg none).time z = t →
        z.val ∈ smoothSet corr ∅ hord hNon hCompat) →
      (∀ t ∈ T, ∀ z ∈ S t, ∃ j, inc z.val ∈ Q.flow.starBall (q j) r) →
      (∫⁻ t in T, (reg none).sliceVolume t (S t)) ≤
        ENNReal.ofReal (2 * A * (256 * closedPastCoarseVolumeConstant) *
          (r : ℝ) ^ 3 * Real.sqrt r) := by
  intro inc S smooth cover
  let hb (j : ι) : ((q j).time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Q.times :=
    full.ge (mem_Iic.mpr ((sub_le_self _ (r ^ 2).coe_nonneg).trans
      (mem_Iic.mp (full.le (q j).time.2))))
  let O (j : ι) : Set (rows none).flow.regularPart :=
    {y | inc y.val ∈ Q.flow.starBall (q j) r}
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  apply time_integrated_counted_parabolic_windows_power_le
    (fun j => ((q j).time : ℝ)) hr' (mul_nonneg (by norm_num) closedPastCoarseVolumeConstant_pos.le)
    count T meas
  intro t ht
  let ts : Ioo a h := ⟨t, inside ht⟩
  apply slice_packing_le_counted_parabolic_windows (reg none) O
    (fun j => ((q j).time : ℝ)) (r : ℝ)
    ((256 * closedPastCoarseVolumeConstant) * (r : ℝ) ^ 4) t (S t)
    (fun x hx => mem_iUnion.mpr (cover t ht x hx))
  · rintro _ ⟨φ, rfl⟩ htφ j
    let s : Q.times := ⟨t, full.ge (mem_Iic.mpr (inside ht).2.le)⟩
    have hopen := Q.flow.isOpen_parabolicNeighborhood_slice (q j) r
      (r ^ 2) (r ^ 2) (hb j) s
    simp only [O, starBall_eq_parabolicBall (hb j)]
    exact hopen.preimage (φ.continuous_slice_of_lipschitz ⟨t, htφ.1⟩)
  · intro j x hx
    exact time_mem_Icc_of_mem_starBall hx
  · intro j
    have bnd := P.original_window_arbitrary_ball_sliceVolume_le hab hS htimes hdim full hH
      (q j) hr (hmargin j) ts (S t ∩ O j) (fun z hz => smooth t ht z hz.1) (by
        intro z hz
        exact (starBall_eq_parabolicBall (hb j)) ▸ hz.2)
    convert bnd using 1
    congr 1
    push_cast
    ring

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
