/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalRadiusAtlas
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashRegularSliceTransfer
import Mathlib.Analysis.Convex.Measure

/-! # The recentered row sees positive regular density almost everywhere

A zero of a chart's continuous heat density has zero mass for that row. Countability
also eliminates chart endpoint times, giving the exact input for pointed Nash transfer.
-/
open Set Filter MeasureTheory Topology Bamler
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped ENNReal NNReal
noncomputable section
universe u
namespace BryantBlueprint
attribute [local instance] borelOf borelSpace_borelOf

/-- The portion of any regular chart on which a past row density vanishes is
null for that row, uniformly in the choice of the terminal pole. -/
theorem ae_positive_heat_density_on_chart {I : Set ℝ} {G : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hleft : ∀ t ∈ I, ∃ a ∈ I, a < t)
    (φ : G.RegularChart) (x : G.SpaceTime) {s : ℝ} (hs : s ∈ interior φ.times)
    (ht : s < x.time) :
    let t : I := ⟨s, φ.times_subset (interior_subset hs)⟩
    ∀ᵐ y ∂G.kernel t x.time ht.le x.point,
      y ∈ range (φ.slice ⟨s, interior_subset hs⟩) → 0 < G.regularPartHeatKernel x ⟨t, y⟩ := by
  intro t
  let a : φ.times := ⟨s, interior_subset hs⟩
  let e := φ.slice a
  let μ := G.kernel t x.time ht.le x.point
  have he : MeasurableEmbedding e := φ.measurableEmbedding_slice_of_leftAccumulation a
    (isLeftAccumulationTime_of_leftOpen hI hleft t.2)
  have hopen : s ∈ φ.openTimes :=
    ⟨a.2, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs)⟩
  have hv := isChartDensityBefore_regularPartHeatKernel hI hleft x φ s hopen ht
  apply (ae_restrict_iff' he.measurableSet_range).mp
  change ∀ᵐ y ∂μ.restrict (range e), 0 < G.regularPartHeatKernel x ⟨t, y⟩
  rw [← he.map_comap, he.ae_map_iff]
  change ∀ᵐ p ∂Measure.comap e μ, 0 < G.regularPartHeatKernel x (φ.toSpaceTime (p, a))
  rw [show Measure.comap e μ = _ from hv.2, ae_withDensity_iff hv.1.measurable.ennreal_ofReal]
  exact Eventually.of_forall fun _ h => ENNReal.ofReal_ne_zero_iff.mp h

namespace PhysicalSourceSlabs
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
    {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
    {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
local notation "P" => ofConjugateHeatFlowSupport μ

/-- After removing one time-null set, all later poles give full mass to the interior
fixed-time charts where their intrinsic two-point kernel density is strictly positive. -/
theorem RadiusAtlas.ae_positive_density_and_chart (hD : D.HasFullKernelMeasure) :
    ∀ᵐ s : ℝ, ∀ hs : s ∈ (P).times, s < 0 → ∀ x : (P).flow.SpaceTime, ∀ h : s < x.time,
      ∀ᵐ y ∂(P).flow.kernel ⟨s, hs⟩ x.time h.le x.point,
        0 < (P).flow.regularPartHeatKernel x ⟨⟨s, hs⟩, y⟩ ∧
          ∃ a : D.chartIndex, ∃ ha : s ∈ interior (D.chart a).lim.times,
            ∃ p : (D.chart a).lim.Carrier, (D.chart a).lim.slice ⟨s, interior_subset ha⟩ p = y := by
  let := D.countable
  have good (j : D.chartIndex) : ∀ᵐ s : ℝ, s ∉ frontier (D.chart j).lim.times := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using
      (convex_iff_ordConnected.mpr (D.chart j).lim.ordConnected_times).addHaar_frontier volume
  filter_upwards [hD, ae_all_iff.mpr good] with s hD hg
  intro hs hneg x ht
  let ν := (P).flow.kernel ⟨s, hs⟩ x.time ht.le x.point
  have hall : ∀ᵐ y ∂ν, (⟨⟨s, hs⟩, y⟩ : (P).flow.SpaceTime) ∈
      ⋃ j, range (D.chart j).lim.toSpaceTime :=
    ae_iff.mpr (hD hs hneg x.time x.point ht)
  have hp (a : D.chartIndex) : ∀ᵐ y ∂ν, ∀ h : s ∈ interior (D.chart a).lim.times,
      (∃ p : (D.chart a).lim.Carrier, (D.chart a).lim.slice ⟨s, interior_subset h⟩ p = y) →
        0 < (P).flow.regularPartHeatKernel x ⟨⟨s, hs⟩, y⟩ := by
    by_cases ha : s ∈ interior (D.chart a).lim.times
    · have hI := D.setting.ordConnected_leftOpen_times none
      exact (ae_positive_heat_density_on_chart hI.1 hI.2 (D.chart a).lim x ha ht).mono
        fun _ hh _ => hh
    · exact Eventually.of_forall fun _ h => (ha h).elim
  filter_upwards [hall, ae_all_iff.mpr hp] with y hy hpos
  obtain ⟨a, q, heq⟩ := mem_iUnion.mp hy
  have htime : (q.2 : ℝ) = s := congrArg (fun z : (P).flow.SpaceTime => z.time.val) heq
  have hsa : s ∈ (D.chart a).lim.times := htime ▸ q.2.2
  have hin : s ∈ interior (D.chart a).lim.times := by
    by_contra hn
    exact hg a ⟨subset_closure hsa, hn⟩
  have he := ((D.chart a).lim.eq_slice_of_toSpaceTime_eq (t := ⟨s, hsa⟩) heq).2
  exact ⟨hpos a hin ⟨q.1, he⟩, a, hin, q.1, he⟩
end PhysicalSourceSlabs
end BryantBlueprint
