/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.AEBufferedVitaliCover
import CheegerColdingNaber.MeasureTheory.VariableSlopeEnergyPreparation

/-! Finite buffered coarse-slope regions constructed from actual anchor estimates. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory

/-- Actual variable pointwise anchors and locally integrable squared slopes
construct finite continuity regions with coarse pair bounds and prescribed
triple-ball mean energy-density oscillation. Separation is positive, with no
claimed uniform scale-ratio estimate. -/
theorem exists_finite_variable_slope_energy_cover
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] {F : X → ℝ} {A ξ χ : ℝ≥0}
    (hF : LipschitzWith A F) (hξ : 0 < ξ) (hχ : 0 < χ)
    {G : Set X} (hG : MeasurableSet G) (hfin : μ G ≠ ∞)
    (K : X → ℝ) (hK : ∀ x ∈ G, 0 ≤ K x)
    (hKI : LocallyIntegrable (fun x => K x ^ 2) μ)
    {Rmax ψ : ℝ} (hmax : 0 < Rmax) (hψ : 0 < ψ)
    (hlocal : ∀ x ∈ G, ∃ r : ℝ, 0 < r ∧
      ∀ y, dist x y < r → |F x - F y| ≤ K x * dist x y)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ v : Set (X × ℝ), v.Finite ∧ ∃ (r : v → ℝ) (d : ℝ≥0),
      0 < d ∧
      (∀ j : v, j.val.1 ∈ G ∧ 0 < r j ∧ r j < j.val.2 ∧ j.val.2 < Rmax) ∧
      (∀ j : v, ∀ x ∈ closedBall j.val.1 j.val.2,
        ∀ y ∈ closedBall j.val.1 j.val.2, (ξ : ℝ) * j.val.2 < dist x y →
          |F x - F y| ≤ (K j.val.1 + χ) * dist x y) ∧
      (∀ j : v, (⨍ y in closedBall j.val.1 (3 * j.val.2),
        |K y ^ 2 - K j.val.1 ^ 2| ∂μ) < ψ) ∧
      (∀ j : v, μ (frontier (ball j.val.1 (r j))) = 0) ∧
      (∀ j k : v, j ≠ k → ∀ x ∈ closedBall j.val.1 (r j),
        ∀ y ∈ closedBall k.val.1 (r k), (d : ℝ) ≤ dist x y) ∧
      μ (G \ ⋃ j : v, ball j.val.1 (r j)) < ε := by
  let P (z : X) (R : ℝ) := R < Rmax ∧
    (∀ x ∈ closedBall z R, ∀ y ∈ closedBall z R, (ξ : ℝ) * R < dist x y →
      |F x - F y| ≤ (K z + χ) * dist x y) ∧
    (⨍ y in closedBall z (3 * R), |K y ^ 2 - K z ^ 2| ∂μ) < ψ
  have hP : ∀ᵐ z ∂μ.restrict G, ∀ᶠ R in 𝓝[>] (0 : ℝ), P z R := by
    filter_upwards [ae_eventually_coarse_slope_and_energy_oscillation
      μ hF hξ hχ hG K hK hKI hlocal hψ] with z hz
    exact ((gt_mem_nhds hmax).filter_mono nhdsWithin_le_nhds).and hz
  obtain ⟨v, hv, r, d, hd, hp, hbd, hsep, hmass⟩ :=
    exists_finite_buffered_continuity_cover_of_ae μ hG hfin P hP hε
  exact ⟨v, hv, r, d, hd, fun j => ⟨(hp j).1, (hp j).2.1,
    (hp j).2.2.1, (hp j).2.2.2.1⟩, fun j => (hp j).2.2.2.2.1,
      fun j => (hp j).2.2.2.2.2, hbd, hsep, hmass⟩
end MeasureTheory
