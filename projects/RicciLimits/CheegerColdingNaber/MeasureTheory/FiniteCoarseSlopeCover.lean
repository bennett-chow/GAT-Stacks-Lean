/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.AEBufferedVitaliCover
import CheegerColdingNaber.MeasureTheory.DensityCoarseSlope

/-! Finite buffered coarse-slope regions constructed from actual anchor estimates. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory

/-- Actual uniform anchor estimates produce finite separated continuity
regions covering almost all the good set, with coarse target slopes on their
outer buffers. No finite family or coarse pair estimate is an input. The
separation is positive but has no asserted uniform relation to the radii. -/
theorem exists_finite_buffered_coarse_slope_cover
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] {F : X → ℝ} {A K ξ χ : ℝ≥0}
    (hF : LipschitzWith A F) (hξ : 0 < ξ) (hχ : 0 < χ)
    {G : Set X} (hG : MeasurableSet G) (hfin : μ G ≠ ∞)
    {r₀ Rmax : ℝ} (hr₀ : 0 < r₀) (hmax : 0 < Rmax)
    (hanchor : ∀ w ∈ G, ∀ y, dist w y ≤ r₀ → |F w - F y| ≤ (K : ℝ) * dist w y)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ v : Set (X × ℝ), v.Finite ∧ ∃ (r : v → ℝ) (d : ℝ≥0),
      0 < d ∧
      (∀ j : v, j.val.1 ∈ G ∧ 0 < r j ∧ r j < j.val.2 ∧ j.val.2 < Rmax) ∧
      (∀ j : v, ∀ x ∈ closedBall j.val.1 j.val.2,
        ∀ y ∈ closedBall j.val.1 j.val.2, (ξ : ℝ) * j.val.2 < dist x y →
          |F x - F y| ≤ ((K : ℝ) + χ) * dist x y) ∧
      (∀ j : v, μ (frontier (ball j.val.1 (r j))) = 0) ∧
      (∀ j k : v, j ≠ k → ∀ x ∈ closedBall j.val.1 (r j),
        ∀ y ∈ closedBall k.val.1 (r k), (d : ℝ) ≤ dist x y) ∧
      μ (G \ ⋃ j : v, ball j.val.1 (r j)) < ε := by
  let P (z : X) (R : ℝ) := R < Rmax ∧
    ∀ x ∈ closedBall z R, ∀ y ∈ closedBall z R, (ξ : ℝ) * R < dist x y →
      |F x - F y| ≤ ((K : ℝ) + χ) * dist x y
  have hP : ∀ᵐ z ∂μ.restrict G, ∀ᶠ R in 𝓝[>] (0 : ℝ), P z R := by
    filter_upwards [ae_eventually_coarse_slope_of_anchor_bounds
      μ hF hξ hχ G hr₀ hanchor] with z hz
    exact ((gt_mem_nhds hmax).filter_mono nhdsWithin_le_nhds).and hz
  obtain ⟨v, hv, r, d, hd, hp, hbd, hsep, hmass⟩ :=
    exists_finite_buffered_continuity_cover_of_ae μ hG hfin P hP hε
  exact ⟨v, hv, r, d, hd, fun j => ⟨(hp j).1, (hp j).2.1,
    (hp j).2.2.1, (hp j).2.2.2.1⟩, fun j => (hp j).2.2.2.2, hbd, hsep, hmass⟩
end MeasureTheory
