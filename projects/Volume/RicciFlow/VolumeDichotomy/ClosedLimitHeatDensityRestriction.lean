/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDerived
import RicciFlow.Bamler.MetricFlow.RegularChartTimeLift
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientPointConvergence

/-! # The physical kernel through an open time restriction

The equality is proved from the literal kernel measure and uniqueness of
continuous nonnegative chart densities. It does not identify arbitrary regular
loci or replace the original kernel by an unrelated fundamental solution.
-/
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal
universe u
namespace Bamler.MetricFlow
variable {I J : Set ℝ} {F : MetricFlow.{u} I}

/-- At an earlier restricted chart point, the restricted and original physical
heat kernels agree, for every later pole retained by the time restriction. -/
theorem regularPartHeatKernel_restrict_chart
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (hJI : J ⊆ I) (hJ : J.OrdConnected)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (x : (F.restrict hJI).SpaceTime) (φ : (F.restrict hJI).RegularChart)
    {s : ℝ} (hs : s ∈ φ.openTimes) (hsx : s < x.time) (y : φ.Carrier) :
    (F.restrict hJI).regularPartHeatKernel x (φ.toSpaceTime (y, ⟨s, hs.1⟩)) =
      F.regularPartHeatKernel (F.restrictSpaceTimeEquiv hJI x).val
        (F.restrictSpaceTimeEquiv hJI (φ.toSpaceTime (y, ⟨s, hs.1⟩))).val := by
  have hleft (t : J) : IsLeftAccumulationTime J t :=
    isLeftAccumulationTime_of_leftOpen hJ hJl t.2
  let X := (F.restrictSpaceTimeEquiv hJI x).val
  let φ' := φ.liftTimeRestrictionOfLeftAccumulation hopen hleft
  have hs' : s ∈ φ'.openTimes := by
    have hm : J ∈ 𝓝[I] s := preimage_coe_mem_nhds_subtype.mp
      (hopen.mem_nhds (show (⟨s, hJI (φ.times_subset hs.1)⟩ : I) ∈
        Subtype.val ⁻¹' J from φ.times_subset hs.1))
    have heq : 𝓝[J] s = 𝓝[I] s := by
      simpa only [inter_eq_right.mpr hJI] using nhdsWithin_inter_of_mem' hm
    exact ⟨hs.1, heq ▸ hs.2⟩
  have hd := isChartDensityBefore_regularPartHeatKernel hI hIl X φ' s hs' hsx
  symm
  apply eq_regularPartHeatKernel_of_comap_eq_withDensity hJ hJl φ x hs hsx hd.1
    (fun p => regularPartHeatKernel_nonneg hI hIl (φ'.slice_mem_regularPart hs' p) hsx) _ y
  exact hd.2

end Bamler.MetricFlow

namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
open _root_.Bamler _root_.Bamler.MetricFlowPair RicciFlow.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The strict-past chart kernel is the original limit kernel at the literal
included pole and earlier point. Neither a new kernel nor a new chart is chosen. -/
theorem original_strict_past_chart_kernel_eq_original (full : Q.times = Iic h)
    (x : (P.originalOpenPairs none).flow.SpaceTime)
    (φ : (P.originalOpenPairs none).flow.RegularChart)
    {s : ℝ} (hs : s ∈ φ.openTimes) (hsx : s < x.time) (y : φ.Carrier) :
    (P.originalOpenPairs none).flow.regularPartHeatKernel x (φ.toSpaceTime (y, ⟨s, hs.1⟩)) =
      Q.flow.regularPartHeatKernel (P.originalOpenPoint none x)
        (P.originalOpenPoint none (φ.toSpaceTime (y, ⟨s, hs.1⟩))) := by
  have hI : Q.times.OrdConnected := full.symm ▸ ordConnected_Iic
  have hIl (t : ℝ) (ht : t ∈ Q.times) : ∃ s ∈ Q.times, s < t := by
    refine ⟨t - 1, full.ge ?_, by linarith⟩
    exact (sub_le_self t zero_le_one).trans (Q.subset ht)
  have hJ : (P.originalOpenPairs none).times.OrdConnected :=
    (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
  have hJl (t : ℝ) (ht : t ∈ (P.originalOpenPairs none).times) :
      ∃ s ∈ (P.originalOpenPairs none).times, s < t := by
    refine ⟨t - 1, (P.originalOpenPairs_times full none).ge ?_, by linarith⟩
    exact (sub_lt_self t zero_lt_one).trans ((P.originalOpenPairs_times full none).le ht)
  have hopen : IsOpen (Subtype.val ⁻¹' (P.originalOpenPairs none).times : Set Q.times) := by
    have heq : (Subtype.val ⁻¹' (P.originalOpenPairs none).times : Set Q.times) =
        Subtype.val ⁻¹' Iio h := by
      ext t
      change ((t : ℝ) ∈ Iio h ∧ (t : ℝ) ∈ Q.times) ↔ (t : ℝ) ∈ Iio h
      exact and_iff_left t.property
    rw [heq]
    exact isOpen_Iio.preimage continuous_subtype_val
  exact _root_.Bamler.MetricFlow.regularPartHeatKernel_restrict_chart (F := Q.flow) hI hIl
    inter_subset_right hJ hopen hJl x φ hs hsx y

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
