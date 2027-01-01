/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPart
import RicciFlow.Bamler.MetricFlow.Pair
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Regular charts contain real time neighborhoods on conull domains -/

open Set Filter MeasureTheory
open scoped Topology
namespace Bamler.MetricFlowPair
universe u
variable {I : Set ℝ} (P : MetricFlowPair.{u} I)

/-- At an interior ambient time, an interval which is a relative neighborhood
in the actual time domain contains an ordinary open neighborhood. Real times
on both sides exist because the exceptional time set has measure zero. -/
theorem mem_interior_of_ordConnected_nhdsWithin {J : Set ℝ} (hJ : J.OrdConnected)
    {t : ℝ} (ht : t ∈ interior I) (h : J ∈ 𝓝[P.times] t) : t ∈ interior J := by
  obtain ⟨V,hV,hVJ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  obtain ⟨l,r,⟨hl,hr⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hV (mem_interior_iff_mem_nhds.mp ht))
  have htwo (a b : ℝ) (hab : a < b) (hs : Ioo a b ⊆ Ioo l r) :
      ∃ x ∈ Ioo a b, x ∈ J := by
    by_contra! hn
    have hzero := measure_mono_null (t := I \ P.times) (s := Ioo a b) (by
      intro y hy
      obtain ⟨hyV,hyI⟩ := hsub (hs hy)
      exact ⟨hyI,fun hyt => hn y hy (hVJ ⟨hyV,hyt⟩)⟩) P.null_compl
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hzero
    linarith
  obtain ⟨a,ha,haJ⟩ := htwo l t hl (Ioo_subset_Ioo_right hr.le)
  obtain ⟨b,hb,hbJ⟩ := htwo t r hr (Ioo_subset_Ioo_left hl.le)
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (Ioo_mem_nhds ha.2 hb.1)
    (fun y hy => hJ.out haJ hbJ ⟨hy.1.le,hy.2.le⟩))

/-- A regular point of a metric flow pair at an interior ambient time has
an actual regular chart with a genuine open time interval about the point. -/
theorem exists_regularChart_interior_time {t : P.times} (ht : (t : ℝ) ∈ interior I)
    {x : P.flow.Slice t} (hx : P.flow.IsRegularPoint ⟨t, x⟩) :
    ∃ (φ : P.flow.RegularChart) (hφ : (t : ℝ) ∈ interior φ.times) (p : φ.Carrier),
      φ.slice ⟨t,interior_subset hφ⟩ p = x := by
  obtain ⟨φ,h,⟨p,s⟩,he⟩ := hx
  have hst := congrArg (fun z : P.flow.SpaceTime => (z.time : ℝ)) he
  change (s : ℝ) = (t : ℝ) at hst
  obtain ⟨s,hs⟩ := s
  change s = (t : ℝ) at hst
  subst s
  refine ⟨φ,P.mem_interior_of_ordConnected_nhdsWithin φ.ordConnected_times ht h,p,?_⟩
  simpa only [MetricFlow.RegularChart.toSpaceTime, MetricFlow.SpaceTime.mk.injEq,
    heq_eq_eq, true_and] using he

end Bamler.MetricFlowPair
