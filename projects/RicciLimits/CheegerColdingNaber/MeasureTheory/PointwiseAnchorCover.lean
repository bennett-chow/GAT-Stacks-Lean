/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.FiniteCoarseSlopeCover
import CheegerColdingNaber.MeasureTheory.UniformAnchorPreparation

/-! Finite buffered coarse-slope regions constructed from actual anchor estimates. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory

/-- Pointwise local slope bounds yield actual finite buffered coarse-slope
regions covering all but an arbitrarily small prescribed mass. The uniform
anchor scale, large good subset, and finite region family are all constructed. -/
theorem exists_finite_coarse_cover_of_pointwise_anchors
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] {F : X → ℝ} {A K ξ χ : ℝ≥0}
    (hF : LipschitzWith A F) (hξ : 0 < ξ) (hχ : 0 < χ)
    {G : Set X} (hG : MeasurableSet G) (hfin : μ G ≠ ∞)
    {Rmax : ℝ} (hmax : 0 < Rmax)
    (hlocal : ∀ w ∈ G, ∃ r : ℝ, 0 < r ∧
      ∀ y, dist w y < r → |F w - F y| ≤ (K : ℝ) * dist w y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Set (X × ℝ), v.Finite ∧ ∃ (r : v → ℝ) (d : ℝ≥0),
      0 < d ∧
      (∀ j : v, j.val.1 ∈ G ∧ 0 < r j ∧ r j < j.val.2 ∧ j.val.2 < Rmax) ∧
      (∀ j : v, ∀ x ∈ closedBall j.val.1 j.val.2,
        ∀ y ∈ closedBall j.val.1 j.val.2, (ξ : ℝ) * j.val.2 < dist x y →
          |F x - F y| ≤ ((K : ℝ) + χ) * dist x y) ∧
      (∀ j : v, μ (frontier (ball j.val.1 (r j))) = 0) ∧
      (∀ j k : v, j ≠ k → ∀ x ∈ closedBall j.val.1 (r j),
        ∀ y ∈ closedBall k.val.1 (r k), (d : ℝ) ≤ dist x y) ∧
      μ (G \ ⋃ j : v, ball j.val.1 (r j)) < ENNReal.ofReal ε := by
  have hhalf : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨G', hG'G, hG', hloss, r₀, hr₀, hanchor⟩ :=
    exists_uniform_anchor_radius_large_subset μ hF.continuous hG hfin hlocal hhalf
  obtain ⟨v, hv, r, d, hd, hp, hc, hbd, hsep, hmass⟩ :=
    exists_finite_buffered_coarse_slope_cover μ hF hξ hχ hG'
      (measure_ne_top_of_subset hG'G hfin) hr₀ hmax hanchor hhalf
  refine ⟨v, hv, r, d, hd, fun j => ⟨hG'G (hp j).1, (hp j).2⟩, hc, hbd, hsep, ?_⟩
  have hsub : (G \ ⋃ j : v, ball j.val.1 (r j)) ⊆
      (G \ G') ∪ (G' \ ⋃ j : v, ball j.val.1 (r j)) := by
    intro x hx
    by_cases hx' : x ∈ G'
    · exact Or.inr ⟨hx', hx.2⟩
    · exact Or.inl ⟨hx.1, hx'⟩
  have hsum : μ (G \ G') + μ (G' \ ⋃ j : v, ball j.val.1 (r j)) <
      ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hloss hmass
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ ε / 2)
    (by positivity : 0 ≤ ε / 2), add_halves] at hsum
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans_lt hsum
end MeasureTheory
