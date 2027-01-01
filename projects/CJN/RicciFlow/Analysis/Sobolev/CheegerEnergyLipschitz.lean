/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.CheegerEnergyContraction
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Lipschitz scalar compositions fixing zero act on actual L2 classes and
increase Cheeger energy by at most the square of their Lipschitz constant.
The zero-constant and infinite-energy cases are included explicitly. -/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

theorem lipschitzPreEnergy_comp_le_mul {μ : Measure X} {ψ : ℝ → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (f : X → ℝ) :
    lipschitzPreEnergy μ (ψ ∘ f) ≤ (K : ℝ≥0∞) ^ 2 * lipschitzPreEnergy μ f := by
  unfold lipschitzPreEnergy
  calc
    _ ≤ (2 : ℝ≥0∞)⁻¹ * ∫⁻ x, (K : ℝ≥0∞) ^ 2 * asymptoticLipschitz f x ^ 2 ∂μ := by
      gcongr 1
      apply lintegral_mono
      intro x
      simpa only [mul_pow] using pow_le_pow_left' (asymptoticLipschitz_comp_le hψ f x) 2
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by finiteness)]
      ac_rfl

theorem cheegerEnergy_compLp_le_mul {μ : Measure X} {ψ : ℝ → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (h0 : ψ 0 = 0) (u : Lp ℝ 2 μ) :
    cheegerEnergy μ (hψ.compLp h0 u) ≤ (K : ℝ≥0∞) ^ 2 * cheegerEnergy μ u := by
  by_cases hK : K = 0
  · subst K
    have hψzero : ψ = fun _ => 0 := by
      funext x
      have h := hψ.dist_le_mul x 0
      apply dist_le_zero.mp
      simpa only [h0, NNReal.coe_zero, zero_mul] using h
    have hcomp : hψ.compLp h0 u = 0 := by
      apply Lp.ext
      filter_upwards [hψ.coeFn_compLp h0 u, Lp.coeFn_zero ℝ 2 μ] with x hx hz
      simpa only [Function.comp_apply, hψzero, hz, Pi.zero_apply] using hx
    simp only [hcomp, cheegerEnergy_zero, ENNReal.coe_zero, zero_pow (by decide : 2 ≠ 0),
      zero_mul, le_refl]
  · by_cases hu : cheegerEnergy μ u = ∞
    · simp [hu, hK]
    · obtain ⟨f, L, hL, hf, hlim, hE⟩ := exists_cheegerEnergy_recovery u hu
      have hconv := (hψ.continuous_compLp h0).tendsto u |>.comp hlim
      have hbound (n : ℕ) : cheegerEnergy μ (hψ.compLp h0 ((hf n).toLp (f n))) ≤
          (K : ℝ≥0∞) ^ 2 * lipschitzPreEnergy μ (f n) := by
        rw [hψ.compLp_toLp_real h0 (hf n)]
        let g : X →ᵇ ℝ := (f n).comp ψ hψ
        have hg : LipschitzWith (K * L n) g := by
          change LipschitzWith (K * L n) (ψ ∘ f n)
          exact hψ.comp (hL n)
        exact (cheegerEnergy_le_lipschitzPreEnergy g hg (hψ.comp_memLp h0 (hf n))).trans
          (lipschitzPreEnergy_comp_le_mul hψ (f n))
      have he := ((ENNReal.continuous_const_mul (a := (K : ℝ≥0∞) ^ 2)
        (by finiteness)).tendsto (cheegerEnergy μ u)).comp hE
      exact (cheegerEnergy_le_liminf hconv).trans
        ((liminf_le_liminf (Eventually.of_forall hbound)).trans he.liminf_eq.le)
end MeasureTheory
