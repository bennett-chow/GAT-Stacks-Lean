/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicWindowPointConvergence
import RicciFlow.Bamler.MetricFlow.PointConvergenceCongr
import RicciFlow.Bamler.MetricFlow.RestrictionTopology

/-! # Finite early-row replacement on a prescribed open window -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair

set_option backward.isDefEq.respectTransparency false in
/-- An admitted limit point and eventual source admission give an actual
restricted point family. The limit is unchanged, and the finitely many
unadmitted source points are the only points that can be replaced. -/
theorem closedPointConvergesWithin_select_open_window
    {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A W J : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (openW : IsOpen W) (X : ∀ o, (P o).flow.SpaceTime)
    (inside : ((X none).time : ℝ) ∈ W)
    (nonempty : ∀ k, ∃ s ∈ (P (some k)).times, s ∈ W)
    (converges : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) J) :
    let incl o (y : (restrictFamily P W o).flow.SpaceTime) :=
      ((P o).flow.restrictSpaceTimeEquiv inter_subset_right y).val
    ∃ Y : ∀ o, (restrictFamily P W o).flow.SpaceTime,
      incl none (Y none) = X none ∧
      (∀ᶠ k in atTop, incl (some k) (Y (some k)) = X (some k)) ∧
      (restrictCorrespondence (P := P) C W).PointConvergesWithin
        (fun o => (Y o).time) (fun o => (Y o).point) (J ∩ W) := by
  classical
  intro incl
  have fallback (k : ℕ) : Nonempty ((restrictFamily P W (some k)).flow.SpaceTime) := by
    obtain ⟨s,hs,hw⟩ := nonempty k
    obtain ⟨y⟩ := (P (some k)).nonempty_slice ⟨s,hs⟩
    exact ⟨⟨⟨s,⟨(P (some k)).subset hs,hw⟩,hs⟩,y⟩⟩
  let y0 : (restrictFamily P W none).flow.SpaceTime :=
    ⟨⟨(X none).time,⟨(P none).subset (X none).time.property,inside⟩,
      (X none).time.property⟩,(X none).point⟩
  let ys (k : ℕ) : (restrictFamily P W (some k)).flow.SpaceTime :=
    if h : ((X (some k)).time : ℝ) ∈ W then
      ⟨⟨(X (some k)).time,⟨(P (some k)).subset (X (some k)).time.property,h⟩,
        (X (some k)).time.property⟩,(X (some k)).point⟩
    else (fallback k).some
  let Y : ∀ o, (restrictFamily P W o).flow.SpaceTime := fun o => match o with
    | none => y0
    | some k => ys k
  have atLimit : incl none (Y none) = X none := rfl
  have eventual : ∀ᶠ k in atTop, incl (some k) (Y (some k)) = X (some k) := by
    filter_upwards [converges.1.eventually (openW.mem_nhds inside)] with k hk
    have hys : ys k =
        (⟨⟨(X (some k)).time,⟨(P (some k)).subset
          (X (some k)).time.property,hk⟩,(X (some k)).time.property⟩,
          (X (some k)).point⟩ : (restrictFamily P W (some k)).flow.SpaceTime) :=
      dite_eq_left hk
    exact (congrArg (incl (some k)) hys).trans (by rfl)
  let Z o := incl o (Y o)
  have unchanged := converges.congr_eventually (x := X) (y := Z) atLimit.symm
    (eventual.mono fun _ h => h.symm)
  have restricted := closedPointConvergesWithin_restrict_window P C
    (fun o => (Z o).time) (fun o => (Y o).time.property.1.2) (fun o => (Z o).point) unchanged
  exact ⟨Y,atLimit,eventual,restricted⟩

end RicciFlow.VolumeDichotomy
