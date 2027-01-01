/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedWindowSmoothnessForGeneralClosedSources
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowAtlas
import RicciFlow.VolumeDichotomy.ClosedRadiusPoleCovers

/-! # A prescribed original comparison chart at a positive-radius representative -/
noncomputable section
open Set Filter DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Positive physical curvature radius on the original rows supplies an actual extracted
comparison chart whose slice takes a chart point to the specified limit point. -/
theorem exists_window_chart_at_positive_original_radius (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E))) (pole : Q.HasSingletonSlice h)
    {a b : ℝ} (hb : b ≤ h) {H : ℝ≥0}
    (hS : Setting (restrictFamily P.poleRows (Ioo a b))
      (restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)) ∅ H)
    (times : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (t : Q.times) (inTime : (t : ℝ) ∈ Ioo a b) (x : Q.flow.Slice t)
    (X : ∀ o, (P.poleRows o).flow.SpaceTime)
    (target : X none = (⟨t, x⟩ : Q.flow.SpaceTime))
    (conv : P.comparison.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) ∅)
    {l : ℝ} (pos : 0 < l) (radius : ∀ᶠ i in atTop, ENNReal.ofReal l ≤
      P.rowCurvatureRadius i (X (some i))) :
    ∃ (σ : ℕ → ℕ) (_ : StrictMono σ)
      (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
        ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
          (Option.map σ)) ∅) (p : K.lim.Carrier) (ht : (t : ℝ) ∈ interior K.lim.times),
      K.lim.slice ⟨t,interior_subset ht⟩ p = x := by
  let R := restrictFamily P.poleRows (Ioo a b) none
  let z : R.flow.SpaceTime := ⟨⟨t,⟨Q.subset t.2,inTime⟩,t.2⟩,x⟩
  have tX : ((X none).time : ℝ) ∈ Ioo a b := by rw [target]; exact inTime
  have smooth := P.original_window_smooth_of_radius_general_model full conc pole hb hS times X
    conv tX pos radius
  let w : R.flow.SpaceTime :=
    ⟨⟨(X none).time,⟨Q.subset (X none).time.2,tX⟩,(X none).time.2⟩,(X none).point⟩
  have wz : w = z := by
    apply (Q.flow.restrictSpaceTimeEquiv (inter_subset_right : R.times ⊆ Q.times)).injective
    exact Subtype.ext target
  let ord := hS.ordConnected_times
  let nontriv o := hS.nontrivial_times o ⟨t,(times o).ge inTime⟩
  let compat := hS.regularPartsCompatible'
  let C := restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)
  have admitted : w ∈ smoothSet C ∅ ord nontriv compat := smooth
  rw [wz] at admitted
  obtain ⟨σ,mono,ι,_,K,cover,_,_,_,_,openTimes⟩ :=
    thm921_atlas_of_setting_isOpen hS ord nontriv compat id strictMono_id
  obtain ⟨v,tv,vb⟩ := exists_between inTime.2
  have member : z ∈ ⋃ i, range (K i).lim.toSpaceTime := by
    rw [cover]
    exact ⟨admitted,v,⟨vb.le.trans hb,inTime.1.trans tv,vb⟩,tv⟩
  obtain ⟨i,⟨⟨p,u⟩,atPoint⟩⟩ := mem_iUnion.mp member
  have clock : (u : ℝ) = t := congrArg (fun y : R.flow.SpaceTime => (y.time : ℝ)) atPoint
  have tm : (t : ℝ) ∈ (K i).lim.times := clock ▸ u.2
  have htu : (⟨(t : ℝ),tm⟩ : (K i).lim.times) = u := Subtype.ext clock.symm
  have atTime := (congrArg (fun r => (K i).lim.toSpaceTime (p,r)) htu).trans atPoint
  refine ⟨σ,mono,K i,p,(openTimes i).interior_eq.symm ▸ tm,?_⟩
  exact eq_of_heq (SpaceTime.mk.inj atTime).2

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
