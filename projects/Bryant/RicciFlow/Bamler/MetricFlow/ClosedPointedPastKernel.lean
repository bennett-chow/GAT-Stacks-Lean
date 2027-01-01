/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ClosedPointedPast
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart
import RicciFlow.Bamler.MetricFlow.LeftAccumulationTime
import RicciFlow.Bamler.MetricFlow.RegularSliceDistanceRestriction
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel

/-! # Intrinsic regular heat kernels on a completed pointed past

Before the terminal singleton the support is the full original slice. A spacetime chart
on the original pair restricts and lifts across the support identification with the same
metric and volume. Uniqueness of continuous densities then identifies the heat kernels.
-/

noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open Bamler.MetricFlow
open scoped Topology ENNReal
universe u
namespace Bamler.MetricFlowPair
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {I : Set ℝ} (P : MetricFlowPair.{u} I) {a b : ℝ} (hb : b ∈ P.times)
  (q : P.flow.Slice ⟨b, hb⟩) (hW : Ioc a b ⊆ P.times) (hT : IsGreatest (Ioc a b) b)
local notation "Q" => P.closedPointedPast (Subtype.mk b hb) q hW hT

/-- The original smooth spacetime chart on the strict past of a terminal support.
Its metric and its carrier are unchanged, and projecting its slices is the original chart. -/
def closedPointedPastRegularChart (φ : P.flow.RegularChart) : (Q).flow.RegularChart :=
  let hUW : Ioo a b ⊆ Ioc a b := Ioo_subset_Ioc_self
  let hL : ∀ t : Ioo a b, IsLeftAccumulationTime (Ioo a b) t :=
    fun t => isLeftAccumulationTime_of_isOpen isOpen_Ioo t.2
  let j := P.closedPointedPastFlowIsometry ⟨b, hb⟩ q hW hT hUW Ioo_subset_Iio_self
  let φ' := φ.restrictFlowTime (hUW.trans hW) ordConnected_Ioo
    (isOpen_Ioo.preimage continuous_subtype_val) hL
  (φ'.mapFlowIsometry j.symm).liftTimeRestrictionOfLeftAccumulation
    (isOpen_Ioo.preimage continuous_subtype_val) hL

/-- At an earlier regular chart point, the density for any pole of the closed pointed
past is its original density, including when the pole lies on the terminal slice. -/
theorem regularPartHeatKernel_closedPointedPast_chart (hI : P.times.OrdConnected)
    (hl : ∀ t ∈ P.times, ∃ s ∈ P.times, s < t) (φ : P.flow.RegularChart)
    (x : (Q).flow.SpaceTime) {s : ℝ} (hs : s ∈ φ.openTimes) (hsW : s ∈ Ioo a b)
    (hsx : s < x.time) (p : φ.Carrier) :
    (Q).flow.regularPartHeatKernel x
      ⟨⟨s, Ioo_subset_Ioc_self hsW⟩, ⟨φ.slice ⟨s, hs.1⟩ p, by
        exact (Set.eq_univ_iff_forall.mp (P.closedPointedPastMeasure_support ⟨b, hb⟩ q hW hT
          ⟨s, Ioo_subset_Ioc_self hsW⟩ hsW.2)) _⟩⟩ =
    P.flow.regularPartHeatKernel ⟨⟨x.time, hW x.time.2⟩, x.point.val⟩
      (φ.toSpaceTime (p, ⟨s, hs.1⟩)) := by
  let hUW : Ioo a b ⊆ Ioc a b := Ioo_subset_Ioc_self
  let j := P.closedPointedPastFlowIsometry ⟨b, hb⟩ q hW hT hUW Ioo_subset_Iio_self
  let ψ := P.closedPointedPastRegularChart hb q hW hT φ
  let X : P.flow.SpaceTime := ⟨⟨x.time, hW x.time.2⟩, x.point.val⟩
  have hψ : s ∈ ψ.openTimes := by
    refine ⟨⟨hs.1, hsW⟩, ?_⟩
    exact inter_mem (nhdsWithin_mono s hW hs.2)
      (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hsW))
  have hκ := φ.mem_kernelTimes_of_mem_nhdsWithin hI hs.2 (φ.times_subset hs.1)
    X.time.2 hsx
  rw [regularPartHeatKernel_toSpaceTime_eq hI hl φ X hs hsx p]
  have hWl (r : ℝ) (hr : r ∈ Ioc a b) : ∃ v ∈ Ioc a b, v < r := by
    obtain ⟨v, hv, hvr⟩ := exists_between hr.1
    exact ⟨v, ⟨hv, hvr.le.trans hr.2⟩, hvr⟩
  apply Eq.symm
  apply eq_regularPartHeatKernel_of_comap_eq_withDensity ordConnected_Ioc hWl ψ x hψ hsx
    (φ.continuous_kernelDensity X hκ) (φ.kernelDensity_nonneg X hκ) _ p
  let i := (j.slice ⟨s, hsW⟩).toHomeomorph.toMeasurableEquiv
  let μ := (Q).flow.kernel ⟨s, hUW hsW⟩ x.time hsx.le x.point
  have hm : μ.map i = P.flow.kernel ⟨s, hW (hUW hsW)⟩ X.time hsx.le X.point :=
    ofConjugateHeatFlowSupport_map_kernel (P.closedPointedPastMeasure ⟨b, hb⟩ q hW hT)
      ⟨s, hUW hsW⟩ x.time hsx.le x.point
  have hcomp := Measure.comap_comap
    (fun A hA => (φ.measurableEmbedding_slice_of_sigmaCompact hs.1).measurableSet_image.mpr hA)
    i.symm.injective (fun A hA => i.symm.measurableSet_image.mpr hA) μ
  apply hcomp.symm.trans
  refine (congrArg (Measure.comap (φ.slice ⟨s, hs.1⟩))
    ((i.symm.map_symm (μ := μ)).symm.trans hm)).trans ?_
  exact φ.comap_kernel_eq_withDensity_kernelDensity X hκ

/-- The strict-past kernel on each regular earlier slice agrees pointwise with the original. -/
theorem regularPartHeatKernel_closedPointedPast (hI : P.times.OrdConnected)
    (hl : ∀ t ∈ P.times, ∃ s ∈ P.times, s < t) (x : (Q).flow.SpaceTime)
    (s : Ioc a b) (hsx : s < x.time) (y : (Q).flow.Slice s)
    (hy : P.flow.IsRegularPoint ⟨⟨s, hW s.2⟩, y.val⟩) :
    (Q).flow.regularPartHeatKernel x ⟨s, y⟩ =
      P.flow.regularPartHeatKernel ⟨⟨x.time, hW x.time.2⟩, x.point.val⟩ ⟨⟨s, hW s.2⟩, y.val⟩ := by
  obtain ⟨r, hr⟩ := s
  obtain ⟨φ, hφ, ⟨⟨p, ⟨v, hv⟩⟩, he⟩⟩ := hy
  have htime : v = r := congrArg (fun z : P.flow.SpaceTime => (z.time : ℝ)) he
  subst v
  have hp : φ.slice ⟨r, hv⟩ p = y.val := eq_of_heq (SpaceTime.mk.inj he).2
  have hrb : r < b := lt_of_lt_of_le (show r < x.time from hsx) x.time.2.2
  have h := P.regularPartHeatKernel_closedPointedPast_chart hb q hW hT hI hl φ x
    ⟨hv, hφ⟩ ⟨hr.1, hrb⟩ hsx p
  change (Q).flow.regularPartHeatKernel x ⟨⟨r, hr⟩, ⟨φ.slice ⟨r, hv⟩ p, _⟩⟩ = _ at h
  convert h using 2
  · exact congrArg (fun z : (Q).flow.Slice ⟨r, hr⟩ => (⟨⟨r, hr⟩, z⟩ : (Q).flow.SpaceTime))
      (Subtype.ext hp.symm)
  · exact he.symm

/-- Any test of the kernel density and its point has the same integral on the two rows
when the original earlier slice is regular. Measurable equivalence permits arbitrary tests. -/
theorem integral_regularPartHeatKernel_closedPointedPast (hI : P.times.OrdConnected)
    (hl : ∀ t ∈ P.times, ∃ s ∈ P.times, s < t) (x : (Q).flow.SpaceTime)
    (s : Ioc a b) (hsx : s < x.time) (hy : ∀ y : P.flow.Slice ⟨s, hW s.2⟩,
      P.flow.IsRegularPoint ⟨⟨s, hW s.2⟩, y⟩) (v : P.flow.Slice ⟨s, hW s.2⟩ → ℝ → ℝ) :
    (∫ y, v y.val ((Q).flow.regularPartHeatKernel x ⟨s, y⟩)
      ∂(Q).flow.kernel s x.time hsx.le x.point) =
    ∫ y, v y (P.flow.regularPartHeatKernel ⟨⟨x.time, hW x.time.2⟩, x.point.val⟩ ⟨⟨s, hW s.2⟩, y⟩)
      ∂P.flow.kernel ⟨s, hW s.2⟩ ⟨x.time, hW x.time.2⟩ hsx.le x.point.val := by
  let X : P.flow.SpaceTime := ⟨⟨x.time, hW x.time.2⟩, x.point.val⟩
  let w (y : P.flow.Slice ⟨s, hW s.2⟩) := v y (P.flow.regularPartHeatKernel X ⟨⟨s, hW s.2⟩, y⟩)
  let μ := (Q).flow.kernel s x.time hsx.le x.point
  have hsW : (s : ℝ) ∈ Ioo a b :=
    ⟨s.2.1, lt_of_lt_of_le (show (s : ℝ) < x.time from hsx) x.time.2.2⟩
  let j := P.closedPointedPastFlowIsometry ⟨b, hb⟩ q hW hT Ioo_subset_Ioc_self Ioo_subset_Iio_self
  let i := (j.slice ⟨s, hsW⟩).toHomeomorph.toMeasurableEquiv
  have hm : μ.map i = P.flow.kernel ⟨s, hW s.2⟩ X.time hsx.le X.point :=
    ofConjugateHeatFlowSupport_map_kernel (P.closedPointedPastMeasure ⟨b, hb⟩ q hW hT)
      s x.time hsx.le x.point
  change _ = ∫ y, w y ∂P.flow.kernel ⟨s, hW s.2⟩ X.time hsx.le X.point
  refine Eq.trans ?_ ((integral_map_equiv (μ := μ) i w).symm.trans
    (congrArg (fun m => ∫ y, w y ∂m) hm))
  apply integral_congr_ae
  exact Eventually.of_forall fun y => congrArg (v y.val)
    (P.regularPartHeatKernel_closedPointedPast hb q hW hT hI hl x s hsx y (hy y.val))

end Bamler.MetricFlowPair
