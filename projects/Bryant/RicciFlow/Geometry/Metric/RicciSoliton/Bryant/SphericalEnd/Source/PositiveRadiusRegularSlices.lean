/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalRadiusAtlas
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.TangentParallelSlices
import RicciFlow.Bamler.MetricFlow.RegularChartInteriorTime
import Mathlib.Analysis.Convex.Measure

/-! # Regular points of full measure and nonconstant heights on the supported tangent slices -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
    {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
    {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
local notation "P" => ofConjugateHeatFlowSupport μ

/-- At almost every negative time the regular points are dense and have full measure
for every later heat kernel, including rows with singular terminal poles. -/
theorem RadiusAtlas.ae_dense_regular_slices (hD : D.HasFullKernelMeasure) :
    ∀ᵐ t : ℝ, ∀ ht : t ∈ (P).times, t < 0 →
      let U := {y : (P).flow.Slice ⟨t, ht⟩ | (P).flow.IsRegularPoint ⟨⟨t, ht⟩, y⟩}
      Dense U ∧ ∀ (s : (P).times) (x : (P).flow.Slice s) (hs : (⟨t, ht⟩ : (P).times) < s),
        ∀ᵐ y ∂((P).flow.kernel ⟨t, ht⟩ s hs.le x), y ∈ U := by
  let := D.countable
  have good (j : D.chartIndex) : ∀ᵐ t : ℝ, t ∉ frontier (D.chart j).lim.times := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using
      (convex_iff_ordConnected.mpr (D.chart j).lim.ordConnected_times).addHaar_frontier volume
  filter_upwards [hD, ae_all_iff.mpr good] with t h hgood
  intro ht hneg
  let U := {y : (P).flow.Slice ⟨t, ht⟩ | (P).flow.IsRegularPoint ⟨⟨t, ht⟩, y⟩}
  have hall (s : (P).times) (x : (P).flow.Slice s) (hs : (⟨t, ht⟩ : (P).times) < s) :
      ∀ᵐ y ∂((P).flow.kernel ⟨t, ht⟩ s hs.le x), y ∈ U := by
    have hh : ∀ᵐ y ∂((P).flow.kernel ⟨t, ht⟩ s hs.le x),
        (⟨⟨t, ht⟩, y⟩ : (P).flow.SpaceTime) ∈ ⋃ j, range (D.chart j).lim.toSpaceTime :=
      ae_iff.mpr (h ht hneg s x hs)
    filter_upwards [hh] with y hy
    obtain ⟨j, q, heq⟩ := mem_iUnion.mp hy
    have htq : (q.2 : ℝ) = t := congrArg (fun z : (P).flow.SpaceTime => (z.time : ℝ)) heq
    have hj : (q.2 : ℝ) ∈ interior (D.chart j).lim.times := by
      by_contra hnot
      exact hgood j (htq ▸ (show (q.2 : ℝ) ∈ frontier (D.chart j).lim.times from
        ⟨subset_closure q.2.2, hnot⟩))
    change (P).flow.IsRegularPoint ⟨⟨t, ht⟩, y⟩
    rw [← heq]
    exact (D.chart j).lim.isRegularPoint q
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hj))
  refine ⟨?_, hall⟩
  let s : (P).times := ⟨0, mem_Iic.mpr le_rfl⟩
  have hs : (⟨t, ht⟩ : (P).times) < s := hneg
  let ν := (P).flow.kernel ⟨t, ht⟩ s hs.le p
  have hsupp : ν.support = univ := by
    rw [show ν.support = (P).flow.sliceSupport ⟨t, ht⟩ from
        ((P).flow.sliceSupport_eq_kernel_support _ _ hs p).symm,
      ← (P).conjugate.support_eq_sliceSupport (P).flow _ _ hs, (P).fullSupport]
  intro y
  rw [mem_closure_iff_nhds]
  intro V hV
  have hy : y ∈ ν.support := hsupp ▸ mem_univ _
  have hpos := (Measure.mem_support_iff_forall _).mp hy _ hV
  obtain ⟨z, hz, hzU⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
    (ae_restrict_of_ae (hall s p hs))
  exact ⟨z, hz, hzU⟩

end BryantBlueprint.PhysicalSourceSlabs
