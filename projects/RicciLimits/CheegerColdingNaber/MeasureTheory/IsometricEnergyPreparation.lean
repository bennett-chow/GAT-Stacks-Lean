/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.IsometricBallAverage
import CheegerColdingNaber.MeasureTheory.DiscreteSlopeEnergyPreparation

/-! Intrinsic preparation transported to the actual ambient realization measure. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

/-- Uniform discrete energy preparation on the metric support gives a large
measurable ambient set with relative coarse-pair bounds and actual ambient-ball
averages. Only the intrinsic measure is assumed doubling. -/
theorem Isometry.exists_ambient_discrete_energy_subset
    {X Z : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MetricSpace Z] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Z] [BorelSpace Z] {e : X → Z} (he : Isometry e)
    (μ : Measure X) [IsFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (F K : Z → ℝ) {A ξ χ : ℝ≥0} (hF : LipschitzWith A (F ∘ e))
    (hξ : 0 < ξ) (hχ : 0 < χ) (hKm : Measurable (K ∘ e))
    {G : Set X} (hG : MeasurableSet G) (hK : ∀ x ∈ G, 0 ≤ K (e x))
    (hKI : LocallyIntegrable (fun x => K (e x) ^ 2) μ)
    (hlocal : ∀ x ∈ G, ∃ r : ℝ, 0 < r ∧ ∀ y,
      dist x y < r → |F (e x) - F (e y)| ≤ K (e x) * dist x y)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrzero : Tendsto r atTop (𝓝 0))
    {N : ℕ} (q : Fin N → ℝ) (hq : ∀ k, 0 < q k) {ψ : ℝ} (hψ : 0 < ψ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ H ⊆ e '' G, MeasurableSet H ∧ (μ.map e) (e '' G \ H) < ε ∧
      ∃ m₀ : ℕ, ∀ z ∈ H, ∀ m ≥ m₀, ∀ k : Fin N,
        (∀ x ∈ range e ∩ closedBall z (r m * q k),
          ∀ y ∈ range e ∩ closedBall z (r m * q k),
          (ξ : ℝ) * (r m * q k) < dist x y →
            |F x - F y| ≤ (K z + χ) * dist x y) ∧
        (⨍ y in closedBall z (3 * (r m * q k)),
          |K y ^ 2 - K z ^ 2| ∂μ.map e) < ψ := by
  obtain ⟨G', hsub, hG', hmass, m₀, htail⟩ :=
    exists_uniform_discrete_slope_energy_subset μ hF hξ hχ hG (K ∘ e) hKm
      hK hKI hlocal r hr hrzero q hq hψ hε
  have hem := he.isClosedEmbedding.measurableEmbedding
  have himG : MeasurableSet (e '' G) := hem.measurableSet_image' hG
  have himG' : MeasurableSet (e '' G') := hem.measurableSet_image' hG'
  have hmass' : (μ.map e) (e '' G \ e '' G') = μ (G \ G') := by
    rw [Measure.map_apply hem.measurable (himG.diff himG'), preimage_sdiff,
      he.injective.preimage_image, he.injective.preimage_image]
  refine ⟨e '' G', image_mono hsub, himG', by rw [hmass']; exact hmass, m₀, ?_⟩
  intro z hz m hm k
  obtain ⟨w, hw, rfl⟩ := hz
  have hh := htail w hw m hm k
  constructor
  · intro x hx y hy hxy
    obtain ⟨a, rfl⟩ := hx.1
    obtain ⟨b, rfl⟩ := hy.1
    have ha : a ∈ closedBall w (r m * q k) := by
      simpa only [mem_closedBall, he.dist_eq] using hx.2
    have hb : b ∈ closedBall w (r m * q k) := by
      simpa only [mem_closedBall, he.dist_eq] using hy.2
    have ht : (ξ : ℝ) * (r m * q k) < dist a b := by rwa [he.dist_eq] at hxy
    simpa only [Function.comp_apply, he.dist_eq] using hh.1 a ha b hb ht
  · rw [he.setAverage_map_closedBall μ (fun y => |K y ^ 2 - K (e w) ^ 2|)]
    exact hh.2
