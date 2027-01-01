/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundMotionGerms
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedAtlasRegularPoints
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicBall

/-! # Synchronous worldline transport over a compact connected round patch -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry
open scoped Topology
universe u
namespace BryantBlueprint
open SphericalEnd
variable {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- An actual regular chart component that tracks its entire spatial domain
over a fixed two-sided interval about the reference time. -/
structure RoundTrackPatch (V : MetricFlowPair.{u} (Iic (0 : ℝ))) (T : ℝ) where
  chart : V.flow.RegularChart
  center : chart.Carrier
  left : ℝ
  right : ℝ
  interior : T ∈ Ioo left right
  neg : right ≤ 0
  in_chart : Icc left right ⊆ chart.openTimes

namespace RoundTrackPatch
variable {T : ℝ} (W : RoundTrackPatch V T) (θ : RoundSliceMarking V T)

def mark {s : ℝ} (hs : s ∈ Ioo W.left W.right) (η : RoundSliceMarking V s)
    (p : W.chart.Carrier) : RoundCylinder :=
  η.equiv (W.chart.slice ⟨s, (W.in_chart (Ioo_subset_Icc_self hs)).1⟩ p)

def patch : Set RoundCylinder := W.mark W.interior θ '' connectedComponent W.center

theorem isOpen_patch : IsOpen (W.patch θ) := by
  let : LocallyConnectedSpace W.chart.Carrier :=
    ChartedSpace.locallyConnectedSpace (Euc W.chart.dim) _
  have hleft : IsLeftAccumulationTime V.times T :=
    isLeftAccumulationTime_of_Ioo_subset W.interior.1 (fun _ hs =>
      W.chart.times_subset (W.in_chart ⟨hs.1.le, hs.2.le.trans W.interior.2.le⟩).1)
  exact (θ.isOpenEmbedding.isOpenMap.comp
    (W.chart.isOpenEmbedding_slice_of_leftAccumulation _ hleft).isOpenMap) _
    isOpen_connectedComponent

theorem exists_motion (hround : HasRoundThreeCylinderSlices Q) (e : Q.AEIsometry V)
    {s : ℝ} (hs : s ∈ Ioo W.left W.right) (η : RoundSliceMarking V s) :
    ∃ A : RoundMotion, ∀ x ∈ connectedComponent W.center,
      A.map (W.mark W.interior θ x) = W.mark hs η x :=
  regularChart_exists_roundMotion hround e W.chart W.center W.neg
    (fun _ h => (W.in_chart h).1) W.interior hs θ η

/-- Coincident spatial marks of two chart worldlines at the reference time
remain coincident at every other common time, in both temporal directions. -/
theorem mark_eq_of_mark_eq (hTI : V.flow.TransitionsTimeIndependent) (Z : RoundTrackPatch V T)
    (p : W.chart.Carrier) (q : Z.chart.Carrier) {s : ℝ} (hs : s ∈ Ioo W.left W.right)
    (ht : s ∈ Ioo Z.left Z.right) (η : RoundSliceMarking V s)
    (hxy : W.mark W.interior θ p = Z.mark Z.interior θ q) : W.mark hs η p = Z.mark ht η q := by
  let J := uIcc T s
  have hW : J ⊆ W.chart.openTimes := (uIcc_subset_Icc (Ioo_subset_Icc_self W.interior)
    (Ioo_subset_Icc_self hs)).trans W.in_chart
  have hZ : J ⊆ Z.chart.openTimes := (uIcc_subset_Icc (Ioo_subset_Icc_self Z.interior)
    (Ioo_subset_Icc_self ht)).trans Z.in_chart
  apply congrArg η.equiv
  apply (RegularChart.toSpaceTime_eq_iff_slice_eq W.chart Z.chart _ _ p q).mp
  apply RegularChart.toSpaceTime_eq_of_transitionsTimeIndependent hTI W.chart Z.chart
    hW hZ left_mem_uIcc right_mem_uIcc
  apply (RegularChart.toSpaceTime_eq_iff_slice_eq W.chart Z.chart _ _ p q).mpr
  exact θ.equiv.injective hxy

end RoundTrackPatch

/-- On a compact preconnected part of a marked reference slice, any sufficiently
nearby slice marking tracks all the actual chart worldlines with one rotation,
one axial sign and one axial translation. The time window is chosen before the
nearby marking and works simultaneously throughout the compact set. -/
theorem exists_common_roundMotion_on_compact (hround : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry V) (hTI : V.flow.TransitionsTimeIndependent)
    {T : ℝ} (θ : RoundSliceMarking V T) {ι : Type*}
    (W : ι → RoundTrackPatch V T) (K : Set RoundCylinder) (hK : IsCompact K)
    (hc : IsPreconnected K) (hcov : K ⊆ ⋃ i, (W i).patch θ) :
    ∃ J : Finset ι, K ⊆ ⋃ i ∈ J, (W i).patch θ ∧
      ∀ᶠ s in 𝓝 T, ∀ η : RoundSliceMarking V s, ∃ A : RoundMotion,
        ∀ i ∈ J, (K ∩ (W i).patch θ).Nonempty →
          ∃ hs : s ∈ Ioo (W i).left (W i).right, ∀ x ∈ connectedComponent (W i).center,
            A.map ((W i).mark (W i).interior θ x) = (W i).mark hs η x := by
  classical
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover _ (fun i => (W i).isOpen_patch θ) hcov
  refine ⟨J, hJ, ?_⟩
  have hnear : ∀ᶠ s in 𝓝 T, ∀ i : J, s ∈ Ioo (W i).left (W i).right :=
    eventually_all.mpr fun i => Ioo_mem_nhds (W i).interior.1 (W i).interior.2
  filter_upwards [hnear] with s hs η
  choose A hA using fun i : J => (W i).exists_motion θ hround e (hs i) η
  let U := fun i : J => (W i).patch θ
  have hagree (i j : J) : EqOn (A i).map (A j).map (U i ∩ U j) := by
    intro z hz
    obtain ⟨p, hp, ep⟩ := hz.1
    obtain ⟨q, hq, eq⟩ := hz.2
    have hm := (W i).mark_eq_of_mark_eq θ hTI (W j) p q (hs i) (hs j) η (ep.trans eq.symm)
    rw [← ep, hA i p hp, hm, ← hA j q hq, eq, ep]
  have hcover : K ⊆ ⋃ i : J, U i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hJ hx)
    obtain ⟨hi, hh⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hh⟩
  obtain ⟨A₀, hA₀⟩ := RoundMotion.exists_eq_for_cover U (fun i => (W i).isOpen_patch θ)
    A hagree K hc hcover
  refine ⟨A₀, fun i hi hne => ⟨hs ⟨i, hi⟩, ?_⟩⟩
  rw [← hA₀ ⟨i, hi⟩ hne]
  exact hA ⟨i, hi⟩

end BryantBlueprint
