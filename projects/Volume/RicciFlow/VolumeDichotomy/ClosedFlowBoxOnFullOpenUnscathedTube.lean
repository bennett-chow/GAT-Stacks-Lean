/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.ChartRealizationProof
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses
import RicciFlow.Bamler.Spacetime.OpenParabolic

/-! # A single flow box over the entire open lifetime of an unscathed tube -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy

set_option maxHeartbeats 1200000 in
-- All chart slices are obtained by survival from the same initial spatial ball.
/-- The actual open unscathed tube is the range of one regular chart on the full
relative open time interval. Its central coordinate is the prescribed point, and all
curvature estimates on the tube hold in this chart up to its open endpoint. -/
theorem regular_flow_box_on_full_open_unscathed_tube {I : Set ℝ} {F : MetricFlow.{u} I}
    (ord : I.OrdConnected) (nontriv : I.Nontrivial)
    (compat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (x : F.regularPart) {D Tm Tp C : ℝ} (rad : 0 < D) (back : 0 < Tm) (forward : 0 < Tp) :
    let M := F.regularPartSpacetime ord nontriv compat
    let t := (x.val.time : ℝ)
    let J := Ioo (t-Tm) (t+Tp) ∩ I
    M.IsOpenUnscathed x D Tm Tp → M.RmBoundedOn (M.openParabolicNbhd x D Tm Tp) C →
      ∃ (φ : F.RegularChart) (c : φ.Carrier), φ.times = J ∧
        (∃ ht : t ∈ φ.times, φ.toSpaceTime (c,⟨t,ht⟩) = x.val) ∧
        range φ.toSpaceTime = Subtype.val '' M.openParabolicNbhd x D Tm Tp ∧
        ∀ (q : φ.times) (u : φ.Carrier),
          CheegerGromovCompactness.curvDerivNorm 0 (φ.metric q) u ≤ C := by
  intro M t J safe curv
  obtain ⟨n,x₀,hx₀⟩ := SliceManifold.exists_val_eq x
  let V := SliceManifold.sliceBallOpens ord nontriv compat n x D
  have incl : J ⊆ I := inter_subset_right
  have openJ (q : ℝ) (hq : q ∈ J) : J ∈ 𝓝[I] q :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hq.1)) self_mem_nhdsWithin
  have surv (y : SliceManifold F t n) (hy : y ∈ V) :
      J ⊆ M.survivalTimes (y : F.regularPart) := safe.2 _ hy
  let Φ := RegularChart.flowBox ord nontriv compat V (ordConnected_Ioo.inter ord) incl openJ surv
  have ht : t ∈ J := ⟨⟨sub_lt_self t back,lt_add_of_pos_right _ forward⟩,x.val.time.2⟩
  let c : V := ⟨x₀,SliceManifold.mem_sliceBallOpens_self ord nontriv compat hx₀ rad⟩
  have evalAt (u : V) (r : J) : Φ.toSpaceTime (u,r) =
      (M.survivalPoint ((u.val : SliceManifold F t n) : F.regularPart) r).val :=
    SliceManifold.mk_flowBoxSlice ord nontriv compat V r (incl r.2) _ u
  have inside (u : V) (q : J) : M.survivalPoint (u.val : F.regularPart) q ∈
      M.openParabolicNbhd x D Tm Tp := by
    have reaches := M.survivesTo_survivalPoint (surv u.val u.property q.property)
    exact ⟨M.mem_parabolicNbhd.mpr ⟨_,u.property,q,Ioo_subset_Icc_self q.2.1,reaches⟩,
      show M.time (M.survivalPoint (u.val : F.regularPart) q) ∈ Ioo (t-Tm) (t+Tp) from
        reaches.time_eq.symm ▸ q.2.1⟩
  refine ⟨Φ,c,rfl,⟨ht,?_⟩,?_,?_⟩
  · exact (RegularChart.toSpaceTime_flowBox_self ord nontriv compat V _ incl openJ surv ht c).trans
      (congrArg Subtype.val hx₀)
  · ext z
    constructor
    · rintro ⟨⟨u,q⟩,rfl⟩
      exact ⟨_,inside u q,(evalAt u q).symm⟩
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨y,hy,q,_,reached⟩ := M.mem_parabolicNbhd.mp hw.1
      have fin : M.sliceEDist t (x₀ : F.regularPart) y < ⊤ := by
        rw [hx₀]
        exact hy.2.trans_le le_top
      obtain ⟨u,hu⟩ := SliceManifold.exists_val_eq_of_sliceEDist_lt_top ord nontriv compat x₀ fin
      let a : V := ⟨u,show (u : F.regularPart) ∈ M.sliceBall x D from hu.symm ▸ hy⟩
      have qJ : q ∈ J := by
        rw [← reached.time_eq]
        exact ⟨hw.2,w.val.time.2⟩
      refine ⟨(a,⟨q,qJ⟩),(evalAt a ⟨q,qJ⟩).trans ?_⟩
      exact congrArg Subtype.val ((congrArg (fun b => M.survivalPoint b q) hu).trans
        reached.survivalPoint_eq)
  · intro q u
    let hq : (q : ℝ) ∈ Φ.openTimes := ⟨q.2,openJ q q.2⟩
    apply curv Φ.toRegularPartChart ⟨Φ,rfl⟩ (u,⟨q,hq⟩)
    have same : Φ.toRegularPartChart (u,⟨q,hq⟩) = M.survivalPoint (u.val : F.regularPart) q :=
      Subtype.ext (evalAt u q)
    exact same ▸ inside u q

end RicciFlow.VolumeDichotomy
