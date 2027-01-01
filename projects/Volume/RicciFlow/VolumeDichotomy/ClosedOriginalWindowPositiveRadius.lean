/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalPointNash
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowPointConvergence
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowRadiusSmooth

/-! # Actual original positive radii imply window smoothness

The original pole entropy is discharged through an actual terminal ball.
The same admitted source points and the original restricted correspondence
are retained. No converse from intrinsic regularity is asserted.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {n : ℕ} [NeZero n] {N : Type u} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]
  {h B : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- Actual original radii and the presentation's pole entropy suffice on
an admitted open window. No source-point entropy or chart premise remains. -/
theorem original_window_isSmoothAt_of_admitted_original_positive_radius
    (P : ClosedNoncollapsedLimitPresentation (E := EuclideanSpace ℝ (Fin n)) (N := N) hh B Q)
    (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))
    (hterminal : Q.HasSingletonSlice h)
    {a b : ℝ} (hbh : b ≤ h) {H : ℝ≥0}
    (hS : Setting (restrictFamily P.poleRows (Ioo a b))
      (restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)) ∅ H)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (X : ∀ o, (P.poleRows o).flow.SpaceTime)
    (hX : P.comparison.PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) ∅)
    (hW : ∀ o, ((X o).time : ℝ) ∈ Ioo a b)
    {L : ℝ} (hL : 0 < L)
    (hrad : ∀ᶠ k in atTop, ENNReal.ofReal L ≤
      curvatureRadius (toSolutionOn (P.metric k) (closedPoleSlab (P.depth k) h hh))
        (X (some k)).point.val (X (some k)).time) :
    let Y : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).flow.SpaceTime := fun o =>
      ⟨⟨(X o).time, ⟨⟨(P.poleRows o).subset (X o).time.2, hW o⟩, (X o).time.2⟩⟩,
        (X o).point⟩
    IsSmoothAt (restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)) ∅
      hS.ordConnected_times (fun o => hS.nontrivial_times o ⟨_, (Y o).time.2⟩)
      hS.regularPartsCompatible' (Y none) := by
  intro Y
  have hpast : ((X none).time : ℝ) < h := (hW none).2.trans_le hbh
  obtain ⟨R, hR, hball⟩ := P.exists_original_buffered_terminal_ball full hH hterminal X hX hpast
  have hRreal : (1 : ℝ) ≤ R := by exact_mod_cast hR
  let d : ℝ := (X none).time - a
  have hd : 0 < d := sub_pos.mpr (hW none).1
  let ρ : ℝ := min ((R : ℝ) / 2) (min (d / 2) (1 / 2))
  have hρ : 0 < ρ := lt_min (by linarith) (lt_min (half_pos hd) (by norm_num))
  have hρR : ρ ≤ (R : ℝ) / 2 := min_le_left _ _
  have hρd : ρ ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρhalf : ρ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hρsq : ρ ^ 2 ≤ ρ := by
    have hρone : ρ ≤ 1 := by linarith
    nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hρone)]
  have hgap : a < (X none).time - ρ ^ 2 := by
    dsimp only [d] at hd hρd
    linarith
  obtain ⟨Y₀, hN⟩ := P.eventually_original_point_nash_lower_of_terminal_ball
    (fun k => X (some k)) hR ⟨hρ, hρR⟩ hball
  have hY : (restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).PointConvergesWithin
      (fun o => (Y o).time) (fun o => (Y o).point) ∅ :=
    original_pointConvergesWithin_restrict_of_admitted P.poleRows P.comparison
      (fun o => (X o).time) hW (fun o => (X o).point) hX
  exact P.original_window_isSmoothAt_of_eventually_radius_entropy hbh hS htimes Y hY
    (ρ ^ 2) (sq_pos_of_pos hρ) hgap L hL hrad Y₀ hN

/-- The exact original positive-radius consumer. Only the target time must
lie in the window: eventual admission changes no original radius tail. -/
theorem original_window_isSmoothAt_of_original_positive_radius
    (P : ClosedNoncollapsedLimitPresentation (E := EuclideanSpace ℝ (Fin n)) (N := N) hh B Q)
    (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))
    (hterminal : Q.HasSingletonSlice h)
    {a b : ℝ} (hbh : b ≤ h) {H : ℝ≥0}
    (hS : Setting (restrictFamily P.poleRows (Ioo a b))
      (restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)) ∅ H)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (X : ∀ o, (P.poleRows o).flow.SpaceTime)
    (hX : P.comparison.PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) ∅)
    (hW : ((X none).time : ℝ) ∈ Ioo a b)
    {L : ℝ} (hL : 0 < L)
    (hrad : ∀ᶠ k in atTop, ENNReal.ofReal L ≤
      curvatureRadius (toSolutionOn (P.metric k) (closedPoleSlab (P.depth k) h hh))
        (X (some k)).point.val (X (some k)).time) :
    let y : (restrictFamily P.poleRows (Ioo a b) none).flow.SpaceTime :=
      ⟨⟨(X none).time,
        ⟨⟨(P.poleRows none).subset (X none).time.2, hW⟩, (X none).time.2⟩⟩,
        (X none).point⟩
    IsSmoothAt (restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)) ∅
      hS.ordConnected_times
      (fun o => hS.nontrivial_times o ⟨(X none).time, (htimes o).symm ▸ hW⟩)
      hS.regularPartsCompatible' y := by
  intro y
  have hne (o : Option ℕ) : ∃ z : (P.poleRows o).flow.SpaceTime,
      (z.time : ℝ) ∈ Ioo a b := by
    let t : ℝ := (X none).time
    have ht : t ∈ (restrictFamily P.poleRows (Ioo a b) o).times :=
      (htimes o).symm ▸ hW
    let v : (restrictFamily P.poleRows (Ioo a b) o).flow.Slice ⟨t, ht⟩ :=
      Classical.choice ((restrictFamily P.poleRows (Ioo a b) o).nonempty_slice _)
    exact ⟨⟨⟨t, ht.2⟩, v⟩, ht.1.2⟩
  obtain ⟨Z, hZ0, hZe, hZW, hZconv⟩ :=
    exists_original_window_admitted_family P.comparison isOpen_Ioo X hX hW hne
  have hradZ : ∀ᶠ k in atTop, ENNReal.ofReal L ≤
      curvatureRadius (toSolutionOn (P.metric k) (closedPoleSlab (P.depth k) h hh))
        (Z (some k)).point.val (Z (some k)).time := by
    filter_upwards [hrad, hZe] with k hk he
    have hval := congrArg (fun z : (P.poleRows (some k)).flow.SpaceTime =>
      curvatureRadius (toSolutionOn (P.metric k) (closedPoleSlab (P.depth k) h hh))
        z.point.val z.time) he
    rw [hval]
    exact hk
  have H := P.original_window_isSmoothAt_of_admitted_original_positive_radius
    full hH hterminal hbh hS htimes Z hZconv hZW hL hradZ
  have he : (⟨⟨(Z none).time,
      ⟨⟨(P.poleRows none).subset (Z none).time.2, hZW none⟩, (Z none).time.2⟩⟩,
      (Z none).point⟩ : (restrictFamily P.poleRows (Ioo a b) none).flow.SpaceTime) = y := by
    apply ((P.poleRows none).flow.restrictSpaceTimeEquiv
      (inter_subset_right : (Iic h ∩ Ioo a b) ∩ (P.poleRows none).times ⊆
        (P.poleRows none).times)).injective
    apply Subtype.ext
    change Z none = X none
    exact hZ0
  exact he ▸ H
end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
