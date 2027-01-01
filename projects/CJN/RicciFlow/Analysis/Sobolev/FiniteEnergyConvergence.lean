/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeStability
import RicciFlow.Analysis.Sobolev.RelaxedSlopeLipschitzMultiplier

/-!
# Convergence in finite Cheeger energy

Vanishing energy is equivalent to strong convergence of the canonical slope to
zero. Actual relaxed-slope sums and bounded Lipschitz multiplication preserve
vanishing energy, with explicit slope norm bounds. No finite total measure or
quadraticity is needed.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

omit [OpensMeasurableSpace X] in
theorem tendsto_cheegerEnergy_zero_of_relaxedSlope {μ : Measure X}
    (u G : ℕ → Lp ℝ 2 μ) (hG : ∀ n, IsRelaxedSlope μ (u n) (G n))
    (hlim : Tendsto G atTop (𝓝 0)) :
    Tendsto (fun n => cheegerEnergy μ (u n)) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun n => ‖G n‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using hlim.norm.pow 2
  have ht := ENNReal.Tendsto.const_mul
    ((ENNReal.continuous_ofReal.tendsto 0).comp hnorm)
    (a := (2 : ℝ≥0∞)⁻¹) (Or.inr (by norm_num))
  have ht' : Tendsto (fun n => (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖G n‖ ^ 2))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero, mul_zero] using ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => bot_le) (fun n => (hG n).cheegerEnergy_le)

theorem tendsto_cheegerEnergy_zero_iff {μ : Measure X}
    (u : ℕ → Lp ℝ 2 μ) (hu : ∀ n, cheegerEnergy μ (u n) ≠ ∞) :
    Tendsto (fun n => cheegerEnergy μ (u n)) atTop (𝓝 0) ↔
      Tendsto (fun n => minimalRelaxedSlope (u n) (hu n)) atTop (𝓝 0) := by
  constructor
  · intro hlim
    have hreal := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hlim
    have hsq : Tendsto (fun n => ‖minimalRelaxedSlope (u n) (hu n)‖ ^ 2)
        atTop (𝓝 (0 : ℝ)) := by
      simpa only [minimalRelaxedSlope_norm_sq, ENNReal.toReal_zero, mul_zero,
        Function.comp_def] using hreal.const_mul 2
    have hn : Tendsto (fun n => ‖minimalRelaxedSlope (u n) (hu n)‖)
        atTop (𝓝 (0 : ℝ)) := by
      simpa only [Function.comp_def, Real.sqrt_sq_eq_abs,
        abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero] using hn
  · exact tendsto_cheegerEnergy_zero_of_relaxedSlope u _
      (fun n => (minimalRelaxedSlope_spec (u n) (hu n)).1)

theorem tendsto_cheegerEnergy_add_zero {μ : Measure X}
    (u v : ℕ → Lp ℝ 2 μ)
    (hu : ∀ n, cheegerEnergy μ (u n) ≠ ∞)
    (hv : ∀ n, cheegerEnergy μ (v n) ≠ ∞)
    (hue : Tendsto (fun n => cheegerEnergy μ (u n)) atTop (𝓝 0))
    (hve : Tendsto (fun n => cheegerEnergy μ (v n)) atTop (𝓝 0)) :
    Tendsto (fun n => cheegerEnergy μ (u n + v n)) atTop (𝓝 0) := by
  apply tendsto_cheegerEnergy_zero_of_relaxedSlope _
    (fun n => minimalRelaxedSlope (u n) (hu n) + minimalRelaxedSlope (v n) (hv n))
    (fun n => (minimalRelaxedSlope_spec (u n) (hu n)).1.add
      (minimalRelaxedSlope_spec (v n) (hv n)).1)
  simpa only [add_zero] using ((tendsto_cheegerEnergy_zero_iff u hu).mp hue).add
    ((tendsto_cheegerEnergy_zero_iff v hv).mp hve)

end MeasureTheory

namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem minimalRelaxedSlope_norm_lipschitz_mul_le {μ : Measure X}
    (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ ∞) (ψ : X →ᵇ ℝ)
    {K : ℝ≥0} (hK : LipschitzWith K ψ) :
    ‖minimalRelaxedSlope (ψ.mulL2 μ u)
      (cheegerEnergy_lipschitz_mul_ne_top u _ hu ψ hK
        (BoundedContinuousFunction.coeFn_mulL2 ψ μ u))‖ ≤
      ‖ψ‖ * ‖minimalRelaxedSlope u hu‖ + K * ‖u‖ := by
  let G := minimalRelaxedSlope u hu
  obtain ⟨w, R, hR, hw, hrepr⟩ := (minimalRelaxedSlope_spec u hu).1.exists_lipschitz_mul ψ hK
  have he : w = ψ.mulL2 μ u := by
    apply Lp.ext
    filter_upwards [hw, BoundedContinuousFunction.coeFn_mulL2 ψ μ u] with x hx hy
    exact hx.trans hy.symm
  have hR' : IsRelaxedSlope μ (ψ.mulL2 μ u) R := by rwa [← he]
  apply (minimalRelaxedSlope_norm_le _ _ hR').trans
  let A : Lp ℝ 2 μ := ‖ψ‖ • |G| + (K : ℝ) • |u|
  have hRA : ‖R‖ ≤ ‖A‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hrepr, Lp.coeFn_add (‖ψ‖ • |G|) ((K : ℝ) • |u|),
      Lp.coeFn_smul ‖ψ‖ |G|, Lp.coeFn_smul (K : ℝ) |u|,
      Lp.coeFn_abs G, Lp.coeFn_abs u] with x hx ha hb hc hd he'
    have hslope : (asymptoticLipschitz ψ x).toReal ≤ K := by
      simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono
        ENNReal.coe_ne_top (asymptoticLipschitz_le hK x)
    have hAe : A x = ‖ψ‖ * |G x| + (K : ℝ) * |u x| := by
      rw [show A x = _ from ha, Pi.add_apply, hb, hc, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, hd, he']
    rw [hx, hAe, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))
        (mul_nonneg K.coe_nonneg (abs_nonneg _)))]
    calc
      _ ≤ |ψ x| * |G x| + (asymptoticLipschitz ψ x).toReal * |u x| := by
        simpa only [abs_mul, abs_abs, abs_of_nonneg ENNReal.toReal_nonneg] using
          abs_add_le (|ψ x| * G x) ((asymptoticLipschitz ψ x).toReal * |u x|)
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (ψ.norm_coe_le_norm x) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hslope (abs_nonneg _))
  apply hRA.trans
  calc
    ‖A‖ ≤ ‖‖ψ‖ • |G|‖ + ‖(K : ℝ) • |u|‖ := norm_add_le _ _
    _ = _ := by simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg K.coe_nonneg, norm_abs_eq_norm, G]

theorem tendsto_cheegerEnergy_lipschitz_mul_zero {μ : Measure X}
    (u : ℕ → Lp ℝ 2 μ) (hu : ∀ n, cheegerEnergy μ (u n) ≠ ∞)
    (hulim : Tendsto u atTop (𝓝 0))
    (huenergy : Tendsto (fun n => cheegerEnergy μ (u n)) atTop (𝓝 0))
    (ψ : ℕ → X →ᵇ ℝ) {C K : ℝ≥0}
    (hC : ∀ n, ‖ψ n‖ ≤ C) (hK : ∀ n, LipschitzWith K (ψ n)) :
    Tendsto (fun n => cheegerEnergy μ ((ψ n).mulL2 μ (u n))) atTop (𝓝 0) := by
  have hw (n : ℕ) : cheegerEnergy μ ((ψ n).mulL2 μ (u n)) ≠ ∞ :=
    cheegerEnergy_lipschitz_mul_ne_top (u n) _ (hu n) (ψ n) (hK n)
      (BoundedContinuousFunction.coeFn_mulL2 (ψ n) μ (u n))
  apply (tendsto_cheegerEnergy_zero_iff _ hw).mpr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  have hg := ((tendsto_cheegerEnergy_zero_iff u hu).mp huenergy).norm
  have hn := hulim.norm
  have ht : Tendsto (fun n => (C : ℝ) * ‖minimalRelaxedSlope (u n) (hu n)‖ +
      (K : ℝ) * ‖u n‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero, mul_zero, add_zero] using (hg.const_mul (C : ℝ)).add
      (hn.const_mul (K : ℝ))
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) ht
  exact (minimalRelaxedSlope_norm_lipschitz_mul_le (u n) (hu n) (ψ n) (hK n)).trans
    (add_le_add (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)) le_rfl)

end MeasureTheory
