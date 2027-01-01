/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.ShadowContainment
import CheegerColdingNaber.MeasureTheory.MovingSetMass

/-! A genuine moving-shadow mass bound combines uniform geometric
containment, compact target shadows and weak finite-measure convergence. -/

noncomputable section
open Set Metric Filter TopologicalSpace
open scoped Topology ENNReal

namespace MeasureTheory.FiniteMeasure

/-- The upper limit of approximate-shadow mass is bounded by the
actual closed target shadow mass, without assuming measurability of the moving sets. -/
theorem limsup_measure_radialShadow_le
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → FiniteMeasure X} {μ : FiniteMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ))
    {K : ℕ → NonemptyCompacts X} {L : NonemptyCompacts X}
    (hK : Tendsto K atTop (𝓝 L))
    {p : ℕ → X} {p₀ : X} (hp : Tendsto p atTop (𝓝 p₀))
    {a b ε : ℕ → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    (hb : Tendsto b atTop (𝓝 b₀)) (hε : Tendsto ε atTop (𝓝 0))
    {B : ℕ → Set X}
    (hB : ∀ n, ∀ x ∈ B n, a n ≤ dist (p n) x ∧ dist (p n) x ≤ b n ∧
      ∃ z ∈ K n, |dist (p n) x + dist x z - dist (p n) z| ≤ ε n) :
    atTop.limsup (fun n => (μs n : Measure X) (B n)) ≤
      (μ : Measure X) {x : X | a₀ ≤ dist p₀ x ∧ dist p₀ x ≤ b₀ ∧
        ∃ z ∈ L, dist p₀ x + dist x z = dist p₀ z} := by
  apply limsup_measure_movingSet_le hμ
    (isCompact_closed_radialShadow p₀ L.isCompact a₀ b₀).isClosed
  intro r hr
  have hh := eventually_radialShadow_subset_of_defect_tendsto
    hK hp ha hb hε hB isOpen_thickening (self_subset_thickening hr _)
  filter_upwards [hh] with n hn
  exact hn.trans (thickening_subset_cthickening _ _)

end MeasureTheory.FiniteMeasure
