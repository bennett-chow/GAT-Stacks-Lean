/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedSlopeComposition
import CheegerColdingNaber.Analysis.Sobolev.RelaxedEnergyAlgebra

/-! Normal contractions decrease the extended relaxed energy. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A Lipschitz map fixing zero controls relaxed energy by the square of its
Lipschitz constant, including infinite energy and a zero Lipschitz constant. -/
theorem relaxedSlopeEnergy_comp_le (μ : Measure X) (f : Lp ℝ 2 μ)
    {ψ : ℝ → ℝ} {K : ℝ≥0} (hψ : LipschitzWith K ψ) (hψ0 : ψ 0 = 0) :
    relaxedSlopeEnergy μ (hψ.compLp hψ0 f) ≤ (K : ℝ≥0∞) ^ 2 * relaxedSlopeEnergy μ f := by
  by_cases hK : K = 0
  · subst K
    have hz : hψ.compLp hψ0 f = 0 := by
      apply Lp.ext
      filter_upwards [hψ.coeFn_compLp hψ0 f, Lp.coeFn_zero ℝ 2 μ] with x hx hy
      rw [hx, hy]
      change ψ (f x) = 0
      have h := hψ.dist_le_mul (f x) 0
      simpa only [NNReal.coe_zero, zero_mul, hψ0, dist_zero_right, norm_le_zero_iff]
        using h
    simp only [hz, relaxedSlopeEnergy_zero, ENNReal.coe_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_mul, le_refl]
  by_cases hf : relaxedSlopeEnergy μ f = ⊤
  · simp only [hf, ENNReal.mul_top (pow_ne_zero 2 (ENNReal.coe_ne_zero.mpr hK)), le_top]
  have hdom := (relaxedSlopeEnergy_ne_top_iff μ f).mp hf
  let g := minimalRelaxedSlope μ ⟨f, hdom⟩
  have hg := isMinimalRelaxedSlope_minimalRelaxedSlope μ ⟨f, hdom⟩
  change IsMinimalRelaxedSlope μ f g at hg
  have hrel := hg.1.comp_lipschitz hψ hψ0
  have he : relaxedSlopeEnergy μ (hψ.compLp hψ0 f) ≤
      ENNReal.ofReal (‖(K : ℝ) • g‖ ^ 2) :=
    iInf_le_of_le _ (iInf_le_of_le hrel le_rfl)
  rw [hg.energy_eq]
  convert he using 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg K.coe_nonneg, mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow K.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]

/-- Every normal contraction decreases the extended relaxed energy. -/
theorem relaxedSlopeEnergy_contraction_le (μ : Measure X) (f : Lp ℝ 2 μ)
    {ψ : ℝ → ℝ} (hψ : LipschitzWith 1 ψ) (hψ0 : ψ 0 = 0) :
    relaxedSlopeEnergy μ (hψ.compLp hψ0 f) ≤ relaxedSlopeEnergy μ f := by
  simpa only [ENNReal.coe_one, one_pow, one_mul] using relaxedSlopeEnergy_comp_le μ f hψ hψ0
end MeasureTheory
