/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.DensityCoarseSlope
import CheegerColdingNaber.Topology.MetricSpace.CoarseLipschitzExtension

/-! Constructed local approximants from almost-everywhere density and pointwise slopes. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory

/-- On a proper doubling metric measure space, uniform pointwise anchor
bounds construct actual smaller-Lipschitz approximations on almost every small
ball. The uniform error scales with the ball radius and the sampling fraction. -/
theorem ae_eventually_exists_coarse_ball_approximation
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] {F : X → ℝ} {A K ξ χ : ℝ≥0}
    (hF : LipschitzWith A F) (hξ : 0 < ξ) (hχ : 0 < χ)
    (G : Set X) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hanchor : ∀ w ∈ G, ∀ y, dist w y ≤ r₀ → |F w - F y| ≤ (K : ℝ) * dist w y) :
    ∀ᵐ z ∂μ.restrict G, ∀ᶠ R in 𝓝[>] (0 : ℝ),
      ∃ H : X → ℝ, LipschitzWith (K + χ) H ∧
        ∀ x ∈ closedBall z R, |H x - F x| ≤ ((A : ℝ) + K + χ) * ξ * R := by
  filter_upwards [ae_eventually_coarse_slope_of_anchor_bounds μ hF hξ hχ G hr₀ hanchor]
    with z hz
  filter_upwards [hz, self_mem_nhdsWithin] with R hR hR0
  have hpos : 0 < R := hR0
  have hcoe : ((R.toNNReal : ℝ≥0) : ℝ) = R := Real.coe_toNNReal _ hpos.le
  have hs : 0 < ξ * R.toNNReal := mul_pos hξ (Real.toNNReal_pos.mpr hpos)
  obtain ⟨N, H, _, _, _, _, hH, _, hclose⟩ :=
    hF.exists_coarse_lipschitz_extension (K := K + χ)
      (isCompact_closedBall z R).totallyBounded hs (fun x hx y hy hxy => by
        simpa only [NNReal.coe_add] using
          hR x hx y hy (by simpa only [NNReal.coe_mul, hcoe] using hxy))
  refine ⟨H, hH, fun x hx => ?_⟩
  have hh := hclose x hx
  simpa only [NNReal.coe_add, NNReal.coe_mul, hcoe, add_assoc, mul_assoc] using hh
end MeasureTheory
