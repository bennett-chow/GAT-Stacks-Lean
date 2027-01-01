/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupFullMass
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashFullMass

/-! # Positive heat density in the interior of the first-limit charts -/

noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Topology NNReal ENNReal ContDiff Manifold
universe u
namespace BryantBlueprint.FirstBlowupSlab
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} {B : FirstBlowupSlab S t p l a b}
  {F : MetricFlow.{u} (Ioc a b)} {ν : F.ConjugateHeatFlow}
local notation "Q" => ofConjugateHeatFlowSupport ν

/-- After removing one time-null set, all later poles give full mass to the interior
fixed-time charts where their intrinsic two-point kernel density is strictly positive. -/
theorem RadiusAtlas.ae_positive_density_and_chart
    {q : (MetricFlowPair.ofConjugateHeatFlowSupport ν).flow.Slice ⟨b, B.greatest.1⟩}
    (D : B.RadiusAtlas ν q) (hc : (Q).flow.IsHConcentrated (bamlerHn 4))
    {u v : ℝ} (hu : a + 1 < u) (huv : u ≤ v) (hv : v < b) :
    ∀ᵐ s : ℝ, ∀ hs : s ∈ (Q).times, s ∈ Icc u v → ∀ x : (Q).flow.SpaceTime, ∀ h : s < x.time,
      ∀ᵐ y ∂(Q).flow.kernel ⟨s, hs⟩ x.time h.le x.point,
        0 < (Q).flow.regularPartHeatKernel x ⟨⟨s, hs⟩, y⟩ ∧
          ∃ a : D.2.2.chartIndex, ∃ ha : s ∈ interior (D.2.2.chart a).lim.times,
            ∃ p : (D.2.2.chart a).lim.Carrier,
              (D.2.2.chart a).lim.slice ⟨s, interior_subset ha⟩ p = y := by
  let := D.2.2.countable
  have good (j : D.2.2.chartIndex) : ∀ᵐ s : ℝ, s ∉ frontier (D.2.2.chart j).lim.times := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using
      (convex_iff_ordConnected.mpr (D.2.2.chart j).lim.ordConnected_times).addHaar_frontier volume
  filter_upwards [D.ae_full_kernel_on_band hc hu huv hv, ae_all_iff.mpr good] with s hD hg
  intro hs hneg x ht
  let ν := (Q).flow.kernel ⟨s, hs⟩ x.time ht.le x.point
  have hall : ∀ᵐ y ∂ν, (⟨⟨s, hs⟩, y⟩ : (Q).flow.SpaceTime) ∈
      ⋃ j, range (D.2.2.chart j).lim.toSpaceTime :=
    ae_iff.mpr (hD hs hneg x.time x.point ht)
  have hp (a : D.2.2.chartIndex) : ∀ᵐ y ∂ν, ∀ h : s ∈ interior (D.2.2.chart a).lim.times,
      (∃ p : (D.2.2.chart a).lim.Carrier, (D.2.2.chart a).lim.slice ⟨s, interior_subset h⟩ p = y) →
        0 < (Q).flow.regularPartHeatKernel x ⟨⟨s, hs⟩, y⟩ := by
    by_cases ha : s ∈ interior (D.2.2.chart a).lim.times
    · have hI := D.2.2.setting.ordConnected_leftOpen_times none
      exact (ae_positive_heat_density_on_chart hI.1 hI.2 (D.2.2.chart a).lim x ha ht).mono
        fun _ hh _ => hh
    · exact Eventually.of_forall fun _ h => (ha h).elim
  filter_upwards [hall, ae_all_iff.mpr hp] with y hy hpos
  obtain ⟨a, q, heq⟩ := mem_iUnion.mp hy
  have htime : (q.2 : ℝ) = s := congrArg (fun z : (Q).flow.SpaceTime => z.time.val) heq
  have hsa : s ∈ (D.2.2.chart a).lim.times := htime ▸ q.2.2
  have hin : s ∈ interior (D.2.2.chart a).lim.times := by
    by_contra hn
    exact hg a ⟨subset_closure hsa, hn⟩
  have he := ((D.2.2.chart a).lim.eq_slice_of_toSpaceTime_eq (t := ⟨s, hsa⟩) heq).2
  exact ⟨hpos a hin ⟨q.1, he⟩, a, hin, q.1, he⟩
end BryantBlueprint.FirstBlowupSlab
