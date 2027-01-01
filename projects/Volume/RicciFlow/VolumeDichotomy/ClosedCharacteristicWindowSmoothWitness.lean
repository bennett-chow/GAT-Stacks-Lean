/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicWindowPointSelection
import RicciFlow.VolumeDichotomy.ClosedCharacteristicWindowWitnessBounds
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses
import RicciFlow.Bamler.MetricFlow.RegularChartTimeRestriction

/-! # Smooth witnesses on honest finite windows of the original rows -/
noncomputable section
open Set Filter Topology
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- Actual smooth convergence persists on an open finite window. Only finite
early source points may change; each late point, chart metric, spatial slice,
curvature bound and positive volume floor is inherited from the original
witness. The target regular-part compatibility is the native one for the
restricted family. -/
theorem closedSmoothAt_restrict_open_window
    {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A J : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A) {H : ℝ≥0}
    (setting : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hc : RegularPartsCompatible P) {a b : ℝ}
    (hI' : ∀ o, (restrictFamily P (Ioo a b) o).times.OrdConnected)
    (hIn' : ∀ o, (restrictFamily P (Ioo a b) o).times.Nontrivial)
    (hc' : RegularPartsCompatible (restrictFamily P (Ioo a b)))
    (openTimes : ∀ o, IsOpen (restrictFamily P (Ioo a b) o).times)
    (z : (restrictFamily P (Ioo a b) none).flow.SpaceTime)
    (later : ∃ s ∈ I none, (z.time : ℝ) < s)
    (smooth : IsSmoothAt C J hI hIn hc
      (((P none).flow.restrictSpaceTimeEquiv inter_subset_right z).val)) :
    IsSmoothAt (restrictCorrespondence (P := P) C (Ioo a b)) (J ∩ Ioo a b)
      hI' hIn' hc' z := by
  obtain ⟨w⟩ := smooth
  let incl o (y : (restrictFamily P (Ioo a b) o).flow.SpaceTime) :=
    ((P o).flow.restrictSpaceTimeEquiv inter_subset_right y).val
  let X := extend (incl none z) w.point
  have nonempty (k : ℕ) : ∃ s ∈ (P (some k)).times, s ∈ Ioo a b := by
    obtain ⟨s,hs⟩ := (hIn' (some k)).nonempty
    exact ⟨s,hs.2,hs.1.2⟩
  obtain ⟨Y,atLimit,eventual,converges⟩ := closedPointConvergesWithin_select_open_window
    P C isOpen_Ioo X z.time.property.1.2 nonempty w.converges
  have sameLimit : Y none = z := by
    apply ((P none).flow.restrictSpaceTimeEquiv inter_subset_right).injective
    exact Subtype.ext atLimit
  obtain ⟨r,α,positiveR,positiveα,charts⟩ := closedSmoothWitness_chart_bounds_in_window
    setting w later z.time.property.1.2
  have regular : ∀ᶠ k in atTop,
      Y (some k) ∈ (restrictFamily P (Ioo a b) (some k)).flow.regularPart ∧
      RegularUnscathed hI' hIn' hc' (some k) (Y (some k)) (r/2) ∧
      RegularCurvatureBound hI' hIn' hc' (some k) (Y (some k)) (r/2) ∧
      ENNReal.ofReal α ≤ regularBallVolume hI' hIn' hc' (some k) (Y (some k)) (r/2) := by
    filter_upwards [charts,eventual] with k hk equal
    change incl (some k) (Y (some k)) = w.point k at equal
    rw [← equal] at hk
    obtain ⟨φ,y,ht,_,actual,bounds,window⟩ := hk
    let ψ := φ.restrictFlowTime inter_subset_right (hI' (some k))
      ((openTimes (some k)).preimage continuous_subtype_val)
      (fun t => isLeftAccumulationTime_of_isOpen (openTimes (some k)) t.property)
    have time : ((Y (some k)).time : ℝ) ∈ ψ.times :=
      ⟨ht,(Y (some k)).time.property⟩
    have point : ψ.toSpaceTime (y,⟨_,time⟩) = Y (some k) := by
      apply ((P (some k)).flow.restrictSpaceTimeEquiv inter_subset_right).injective
      exact Subtype.ext actual
    have fullWindow : Icc (((Y (some k)).time : ℝ)-r^2)
        ((Y (some k)).time+r^2) ⊆ ψ.openTimes := by
      intro q hq
      have h := window hq
      exact ⟨⟨h.1.1,⟨⟨(P (some k)).subset (φ.times_subset h.1.1),h.2⟩,
        φ.times_subset h.1.1⟩⟩,
        inter_mem ((nhdsWithin_mono _ inter_subset_right) h.1.2) self_mem_nhdsWithin⟩
    have geometry := regularClauses_of_bounds hI' hIn' hc' ψ y time positiveR bounds fullWindow
    exact point ▸ geometry
  rw [← sameLimit]
  refine ⟨{ scale := r/2
            scale_pos := half_pos positiveR
            point := fun k => Y (some k)
            converges := ?_
            regular := regular.mono fun _ h => h.1
            unscathed := regular.mono fun _ h => h.2.1
            curvature := regular.mono fun _ h => h.2.2.1
            volume := (ENNReal.ofReal_pos.mpr positiveα).trans_le
              (le_liminf_of_le (by isBoundedDefault) (regular.mono fun _ h => h.2.2.2))
            terminal := ?_ }⟩
  · exact converges.congr_eventually (x := Y)
      (y := extend (Y none) (fun k => Y (some k))) rfl (Eventually.of_forall fun _ => rfl)
  · intro greatest
    have band := (Y none).time.property.1.2
    obtain ⟨s,hs,after⟩ := later
    have afterY : ((Y none).time : ℝ) < s := by simpa only [sameLimit] using after
    obtain ⟨q,left,right⟩ := exists_between (lt_min afterY band.2)
    have member := (setting.ordConnected none).out (Y none).time.property.1.1 hs
      ⟨left.le,(right.trans_le (min_le_left _ _)).le⟩
    exact (not_le_of_gt left (greatest.2
      ⟨member,band.1.trans left,right.trans_le (min_le_right _ _)⟩)).elim

end RicciFlow.VolumeDichotomy
