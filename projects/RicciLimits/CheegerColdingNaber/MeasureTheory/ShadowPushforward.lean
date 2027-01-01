/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.ShadowImage
import CheegerColdingNaber.MeasureTheory.MovingSetMass

/-! Source-shadow mass passes through the original measured approximation
maps. A.e. measurability suffices; no measurable-image or null-boundary assumption
is imposed. This is the upper-mass part of directional-comparison transfer. -/

noncomputable section
open Set Metric Filter TopologicalSpace
open scoped Topology ENNReal

namespace MeasureTheory.FiniteMeasure

/-- Actual source-shadow outer masses satisfy the target closed-shadow
upper bound under weak convergence of the original pushforwards and vanishing distortion. -/
theorem limsup_measure_source_radialShadow_le
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : ∀ n, FiniteMeasure (X n)) (f : ∀ n, X n → Y)
    (hf : ∀ n, AEMeasurable (f n) (ν n : Measure (X n)))
    {μ : FiniteMeasure Y} (hμ : Tendsto (fun n => (ν n).map (f n)) atTop (𝓝 μ))
    (p : ∀ n, X n) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hdis : ∀ n, ∀ u v : X n, |dist (f n u) (f n v) - dist u v| ≤ δ n)
    {K : ℕ → NonemptyCompacts Y} {L : NonemptyCompacts Y} (hK : Tendsto K atTop (𝓝 L))
    {p₀ : Y} (hp : Tendsto (fun n => f n (p n)) atTop (𝓝 p₀))
    {a b : ℕ → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    (hb : Tendsto b atTop (𝓝 b₀)) {B : ∀ n, Set (X n)}
    (hsource : ∀ n, ∀ x ∈ B n, a n ≤ dist (p n) x ∧ dist (p n) x ≤ b n ∧
      ∃ z : X n, f n z ∈ K n ∧ dist (p n) x + dist x z = dist (p n) z) :
    atTop.limsup (fun n => (ν n : Measure (X n)) (B n)) ≤
      (μ : Measure Y) {x : Y | a₀ ≤ dist p₀ x ∧ dist p₀ x ≤ b₀ ∧
        ∃ z ∈ L, dist p₀ x + dist x z = dist p₀ z} := by
  have hmass := limsup_measure_movingSet_le hμ
    (B := fun n => f n '' B n)
    (isCompact_closed_radialShadow p₀ L.isCompact a₀ b₀).isClosed
    (fun r hr => by
      have hh := eventually_image_radialShadow_subset X f p δ hδ hdis hK hp ha hb hsource
        isOpen_thickening (self_subset_thickening hr _)
      filter_upwards [hh] with n hn
      exact hn.trans (thickening_subset_cthickening _ _))
  apply le_trans _ hmass
  refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
    (by isBoundedDefault) (by isBoundedDefault)
  exact Measure.le_map_apply_image (hf n) (B n)

end MeasureTheory.FiniteMeasure
