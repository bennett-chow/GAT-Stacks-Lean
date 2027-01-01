/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.LocallyFiniteDiscretePreparation

/-! Uniform discrete-scale coarse slope and energy preparation. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
namespace MeasureTheory

/-- Fixed finitely many positive scale factors and any positive base radii
tending to zero admit a common tail on a large measurable set where coarse
slopes and actual squared-slope mean oscillations hold simultaneously. -/
theorem exists_uniform_discrete_slope_energy_subset
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] {F : X → ℝ} {A ξ χ : ℝ≥0}
    (hF : LipschitzWith A F) (hξ : 0 < ξ) (hχ : 0 < χ)
    {G : Set X} (hG : MeasurableSet G) (K : X → ℝ) (hKm : Measurable K)
    (hK : ∀ x ∈ G, 0 ≤ K x) (hKI : LocallyIntegrable (fun x => K x ^ 2) μ)
    (hlocal : ∀ x ∈ G, ∃ r : ℝ, 0 < r ∧
      ∀ y, dist x y < r → |F x - F y| ≤ K x * dist x y)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrzero : Tendsto r atTop (𝓝 0))
    {N : ℕ} (q : Fin N → ℝ) (hq : ∀ k, 0 < q k) {ψ : ℝ} (hψ : 0 < ψ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ G' ⊆ G, MeasurableSet G' ∧ μ (G \ G') < ε ∧
      ∃ m₀ : ℕ, ∀ z ∈ G', ∀ m ≥ m₀, ∀ k : Fin N,
        (∀ x ∈ closedBall z (r m * q k), ∀ y ∈ closedBall z (r m * q k),
          (ξ : ℝ) * (r m * q k) < dist x y →
            |F x - F y| ≤ (K z + χ) * dist x y) ∧
        (⨍ y in closedBall z (3 * (r m * q k)), |K y ^ 2 - K z ^ 2| ∂μ) < ψ := by
  exact exists_uniform_discrete_slope_energy_subset_of_locallyFinite μ hF hξ hχ
    hG (measure_ne_top _ _) K hKm hK hKI hlocal r hr hrzero q hq hψ hε
end MeasureTheory
