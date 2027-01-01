/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.MeasurableBallOscillation
import CheegerColdingNaber.MeasureTheory.MeasurableCoarsePairs
import CheegerColdingNaber.MeasureTheory.UniformDiscretePreparation
import CheegerColdingNaber.MeasureTheory.VariableSlopeEnergyPreparation

/-! Locally finite preparation without restricting the doubling measure. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
namespace MeasureTheory

/-- Fixed finitely many positive scale factors and any positive base radii
tending to zero admit a common tail on a finite-measure good set where coarse
slopes and actual squared-slope mean oscillations hold simultaneously. The
doubling measure itself may have infinite total mass; it is not restricted. -/
theorem exists_uniform_discrete_slope_energy_subset_of_locallyFinite
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] {F : X → ℝ} {A ξ χ : ℝ≥0}
    (hF : LipschitzWith A F) (hξ : 0 < ξ) (hχ : 0 < χ)
    {G : Set X} (hG : MeasurableSet G) (hGfin : μ G ≠ ∞) (K : X → ℝ) (hKm : Measurable K)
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
  let P (m : ℕ) (z : X) := ∀ k : Fin N,
    (∀ x ∈ ball z (2 * (r m * q k)), ∀ y ∈ ball z (2 * (r m * q k)),
      (ξ : ℝ) * (r m * q k) < dist x y →
        |F x - F y| ≤ (K z + χ) * dist x y) ∧
    (⨍ y in closedBall z (3 * (r m * q k)), |K y ^ 2 - K z ^ 2| ∂μ) < ψ
  have hPm (m : ℕ) : MeasurableSet {z | P m z} := by
    have heq : {z | P m z} = ⋂ k : Fin N,
        {z | ∀ x ∈ ball z (2 * (r m * q k)), ∀ y ∈ ball z (2 * (r m * q k)),
          (ξ : ℝ) * (r m * q k) < dist x y →
            |F x - F y| ≤ (K z + χ) * dist x y} ∩
        {z | (⨍ y in closedBall z (3 * (r m * q k)), |K y ^ 2 - K z ^ 2| ∂μ) < ψ} := by
      ext z
      simp only [P, mem_ofPred_eq, mem_iInter, mem_inter_iff]
    rw [heq]
    apply MeasurableSet.iInter
    intro k
    exact (measurableSet_coarse_pairs_ball F K hKm _ _ _).inter
      (measurableSet_lt
        (measurable_average_closedBall_abs_sub μ (hKm.pow_const 2) _) measurable_const)
  have hvalid : ∀ᵐ z ∂μ.restrict G, ∀ᶠ m in atTop, P m z := by
    have hξhalf : 0 < ξ / 2 := div_pos hξ (by norm_num)
    filter_upwards [ae_eventually_coarse_slope_and_energy_oscillation μ hF hξhalf hχ
      hG K hK hKI hlocal hψ,
      ae_eventually_coarse_slope_and_energy_oscillation μ hF hξ hχ
        hG K hK hKI hlocal hψ] with z hcoarse henergy
    apply eventually_all.mpr
    intro k
    have hR : Tendsto (fun m => r m * q k) atTop (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, Eventually.of_forall fun m => mul_pos (hr m) (hq k)⟩
      simpa only [zero_mul] using hrzero.mul_const (q k)
    have h2R : Tendsto (fun m => 2 * (r m * q k)) atTop (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, Eventually.of_forall fun m => mul_pos (by norm_num) (mul_pos (hr m) (hq k))⟩
      simpa only [zero_mul, mul_zero] using (hrzero.mul_const (q k)).const_mul 2
    filter_upwards [h2R.eventually hcoarse, hR.eventually henergy] with m hc he
    refine ⟨?_, he.2⟩
    intro x hx y hy hxy
    apply hc.1 x (ball_subset_closedBall hx) y (ball_subset_closedBall hy)
    simp only [NNReal.coe_div, NNReal.coe_ofNat]
    nlinarith [hxy]
  obtain ⟨G', hsub, hG', hmass, m₀, htail⟩ :=
    exists_uniform_tail_large_subset μ hG hGfin P hPm hvalid hε
  refine ⟨G', hsub, hG', hmass, m₀, ?_⟩
  intro z hz m hm k
  have hh := htail z hz m hm k
  refine ⟨?_, hh.2⟩
  intro x hx y hy hxy
  have hrad : r m * q k < 2 * (r m * q k) := by nlinarith [mul_pos (hr m) (hq k)]
  exact hh.1 x (closedBall_subset_ball hrad hx) y (closedBall_subset_ball hrad hy) hxy
end MeasureTheory
