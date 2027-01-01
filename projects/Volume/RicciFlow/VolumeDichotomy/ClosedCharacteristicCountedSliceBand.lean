/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicCountedTimeWindows
import RicciFlow.VolumeDichotomy.ClosedOriginalCountedStarPacking

/-! # Spacetime packing retains the time extent of each fixed covering ball

A single cover is chosen for the whole band before sampling any slice. The
ordinary time integral therefore gains the full factor2r². This assertion
concerns slice packing on the given spacetime; it makes no trajectory or
chart-continuation assertion.
-/
noncomputable section
open Set MeasureTheory RicciFlow.Geometry
open scoped ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy

private theorem slice_packing_zero_of_no_points_at_time
    {I : Set ℝ} {X : Type u} [TopologicalSpace X] (M : RicciFlowSpacetime I X)
    (t : ℝ) (S : Set X) (empty : ∀ x ∈ S, M.time x ≠ t) :
    M.sliceVolume t S = 0 := by
  apply le_antisymm _ bot_le
  unfold RicciFlowSpacetime.sliceVolume
  refine iSup_le fun k => iSup_le fun φ => iSup_le fun _ => iSup_le fun ht =>
    iSup_le fun U => iSup_le fun _ => iSup_le fun inc => iSup_le fun _ => ?_
  have none (i : Fin k) : U i = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact empty (φ i (x, ⟨t, ht i⟩)) (inc i ⟨x, hx, ht i, rfl⟩)
      (M.time_chart_apply _ _)
  simp [none]

/-- Finite chartwise open covers retain the actual time support of each ball
in their slice-packing bound. No measurability of the covered set is required. -/
theorem slice_packing_le_counted_parabolic_windows
    {I : Set ℝ} {X : Type u} [TopologicalSpace X] (M : RicciFlowSpacetime I X)
    {ι : Type v} [Fintype ι] (O : ι → Set X) (centers : ι → ℝ) (r B t : ℝ)
    (S : Set X) (cover : S ⊆ ⋃ j, O j)
    (hO : ∀ φ ∈ M.atlas, ∀ ht : t ∈ φ.times, ∀ j,
      IsOpen {x | φ (x, ⟨t, ht⟩) ∈ O j})
    (window : ∀ j, ∀ x ∈ O j,
      M.time x ∈ Icc (centers j - r ^ 2) (centers j + r ^ 2))
    (volume : ∀ j, M.sliceVolume t (S ∩ O j) ≤ ENNReal.ofReal B) :
    M.sliceVolume t S ≤ ∑ j,
      (Icc (centers j - r ^ 2) (centers j + r ^ 2)).indicator
        (fun _ => ENNReal.ofReal B) t := by
  classical
  refine (closedSlice_packing_le_sum_on_chartwise_open_cover M t S O cover hO).trans
    (Finset.sum_le_sum fun j _ => ?_)
  by_cases inside : t ∈ Icc (centers j - r ^ 2) (centers j + r ^ 2)
  · rw [Set.indicator_of_mem inside]
    exact volume j
  · rw [Set.indicator_of_notMem inside]
    have zero := slice_packing_zero_of_no_points_at_time M t (S ∩ O j)
      (fun x hx eq => inside (eq ▸ window j x hx.2))
    rw [zero]

/-- A single cover is chosen before sampling the time, so its ordinary
integrated slice packing gains the parabolic time factor2r². -/
theorem time_integrated_slice_packing_of_counted_parabolic_cover
    {I : Set ℝ} {X : Type u} [TopologicalSpace X] (M : RicciFlowSpacetime I X)
    {ι : Type v} [Fintype ι] (O : ι → Set X) (centers : ι → ℝ) (r B : ℝ)
    (T : Set ℝ) (meas : MeasurableSet T) (S : ℝ → Set X)
    (cover : ∀ t ∈ T, S t ⊆ ⋃ j, O j)
    (hO : ∀ t ∈ T, ∀ φ ∈ M.atlas, ∀ ht : t ∈ φ.times, ∀ j,
      IsOpen {x | φ (x, ⟨t, ht⟩) ∈ O j})
    (window : ∀ j, ∀ x ∈ O j,
      M.time x ∈ Icc (centers j - r ^ 2) (centers j + r ^ 2))
    (volume : ∀ t ∈ T, ∀ j, M.sliceVolume t (S t ∩ O j) ≤ ENNReal.ofReal B) :
    (∫⁻ t in T, M.sliceVolume t (S t)) ≤ (Fintype.card ι : ℝ≥0∞) *
      (ENNReal.ofReal B * ENNReal.ofReal (2 * r ^ 2)) := by
  apply time_integrated_counted_parabolic_windows_le centers r B T meas
  intro t ht
  exact slice_packing_le_counted_parabolic_windows M O centers r B t (S t)
    (cover t ht) (hO t ht) window (volume t ht)

end RicciFlow.VolumeDichotomy
