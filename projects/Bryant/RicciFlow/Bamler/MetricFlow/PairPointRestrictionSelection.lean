/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairMeasureConvergenceRestriction
import RicciFlow.Bamler.MetricFlow.PointConvergenceCongr
import RicciFlow.Bamler.MetricFlow.RestrictionTopology
/-! # Eventual point admission under actual pair restriction
Converging points with a limit below the cutoff are admitted eventually. Replace
only finitely many earlier points using nonempty probability slices. Canonical
spacetime inclusion preserves the limit exactly and source points eventually;
actual point convergence is preserved and reflected in the same correspondence.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
universe u v
namespace Bamler.MetricFlowPair
/-- Canonical inclusion and eventual source equality preserve and reflect actual convergence. -/
theorem restrictCorrespondence_pointConvergesWithin_iff_of_eventually_eq
    {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (T : ℝ)
    (X : ∀ o, (P o).flow.SpaceTime) (J : Set ℝ)
    (Y : ∀ o, ((P o).restrict (inter_subset_left : I o ∩ Iio T ⊆ I o)).flow.SpaceTime) :
    let incl := fun o (y : ((P o).restrict
        (inter_subset_left : I o ∩ Iio T ⊆ I o)).flow.SpaceTime) =>
      ((P o).flow.restrictSpaceTimeEquiv
        (inter_subset_right : (I o ∩ Iio T) ∩ (P o).times ⊆ (P o).times) y).val
    incl none (Y none) = X none →
    (∀ᶠ k in atTop, incl (some k) (Y (some k)) = X (some k)) →
    ((restrictIndexedCorrespondence P C (Iio T)).PointConvergesWithin
      (fun o => (Y o).time) (fun o => (Y o).point) (J ∩ Iio T) ↔
      C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) J) := by
  intro incl h0 he
  let Z := fun o => incl o (Y o)
  have hiff := restrictCorrespondence_pointConvergesWithin_iff_of_lt P C T
    (fun o => (Z o).time) (fun o => (Y o).time.2.1.2) (fun o => (Z o).point) J
  refine hiff.trans ⟨fun h => ?_, fun h => ?_⟩
  · exact h.congr_eventually (x := Z) h0 he
  · exact h.congr_eventually (y := Z) h0.symm (he.mono fun _ h => h.symm)

/-- Select admitted points with the same limit and eventually the same original source points. -/
theorem exists_restrictCorrespondence_pointConvergesWithin_of_lt
    {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (T : ℝ)
    (X : ∀ o, (P o).flow.SpaceTime) (J : Set ℝ)
    (ht : ((X none).time : ℝ) < T)
    (hne : ∀ k, ∃ s ∈ (P (some k)).times, s < T)
    (hx : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) J) :
    let incl := fun o (y : ((P o).restrict
        (inter_subset_left : I o ∩ Iio T ⊆ I o)).flow.SpaceTime) =>
      ((P o).flow.restrictSpaceTimeEquiv
        (inter_subset_right : (I o ∩ Iio T) ∩ (P o).times ⊆ (P o).times) y).val
    ∃ Y : ∀ o, ((P o).restrict (inter_subset_left : I o ∩ Iio T ⊆ I o)).flow.SpaceTime,
      incl none (Y none) = X none ∧
      (∀ᶠ k in atTop, incl (some k) (Y (some k)) = X (some k)) ∧
      (restrictIndexedCorrespondence P C (Iio T)).PointConvergesWithin
        (fun o => (Y o).time) (fun o => (Y o).point) (J ∩ Iio T) := by
  classical
  intro incl
  have fallback (k : ℕ) : Nonempty (((P (some k)).restrict
      (inter_subset_left : I (some k) ∩ Iio T ⊆ I (some k))).flow.SpaceTime) := by
    obtain ⟨s, hs, hst⟩ := hne k
    obtain ⟨y⟩ := (P (some k)).nonempty_slice ⟨s, hs⟩
    exact ⟨⟨⟨s, ⟨(P (some k)).subset hs, hst⟩, hs⟩, y⟩⟩
  let y0 : ((P none).restrict (inter_subset_left : I none ∩ Iio T ⊆ I none)).flow.SpaceTime :=
    ⟨⟨(X none).time, ⟨(P none).subset (X none).time.2, ht⟩, (X none).time.2⟩, (X none).point⟩
  let ys (k : ℕ) : ((P (some k)).restrict
      (inter_subset_left : I (some k) ∩ Iio T ⊆ I (some k))).flow.SpaceTime :=
    if h : ((X (some k)).time : ℝ) < T then
      ⟨⟨(X (some k)).time, ⟨(P (some k)).subset (X (some k)).time.2, h⟩,
        (X (some k)).time.2⟩, (X (some k)).point⟩
    else (fallback k).some
  let Y : ∀ o, ((P o).restrict
      (inter_subset_left : I o ∩ Iio T ⊆ I o)).flow.SpaceTime := fun o => match o with
    | none => y0
    | some k => ys k
  have h0 : incl none (Y none) = X none := by
    rfl
  have he : ∀ᶠ k in atTop, incl (some k) (Y (some k)) = X (some k) := by
    filter_upwards [hx.1.eventually (eventually_lt_nhds ht)] with k hk
    dsimp only [Y, ys]
    rw [dite_eq_left hk]
    rfl
  exact ⟨Y, h0, he,
    (restrictCorrespondence_pointConvergesWithin_iff_of_eventually_eq P C T X J Y h0 he).mpr hx⟩

end Bamler.MetricFlowPair

