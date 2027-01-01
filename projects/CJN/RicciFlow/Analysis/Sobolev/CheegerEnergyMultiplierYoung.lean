/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.CheegerEnergyMultiplier

/-! A tunable Young inequality for actual Lipschitz multiplication in
Cheeger energy. The coefficient of the original energy approaches one while
the cutoff-gradient cost remains explicit. This supports compact support
approximation without a fixed multiplicative energy loss. -/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction

private theorem ennreal_add_sq_le_young (a b : ℝ≥0∞) (θ : ℝ≥0) (hθ : 0 < θ) :
    (a + b) ^ 2 ≤ (1 + (θ : ℝ≥0∞)) * a ^ 2 +
      (1 + ((θ⁻¹ : ℝ≥0) : ℝ≥0∞)) * b ^ 2 := by
  by_cases ha : a = ∞
  · simp [ha]
  by_cases hb : b = ∞
  · simp [hb]
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have ht : (0 : ℝ) < θ := hθ
  have h : ((a : ℝ) + b) ^ 2 ≤ (1 + (θ : ℝ)) * (a : ℝ) ^ 2 +
      (1 + (θ : ℝ)⁻¹) * (b : ℝ) ^ 2 := by
    apply (mul_le_mul_iff_right₀ ht).mp
    have he : ((1 + (θ : ℝ)) * (a : ℝ) ^ 2 + (1 + (θ : ℝ)⁻¹) * (b : ℝ) ^ 2 -
        ((a : ℝ) + b) ^ 2) * θ = ((θ : ℝ) * a - b) ^ 2 := by
      field_simp
      ring
    nlinarith [sq_nonneg ((θ : ℝ) * a - b)]
  exact_mod_cast h

namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem lipschitzPreEnergy_mul_le_young {μ : Measure X} (f g : X →ᵇ ℝ) {L : ℝ≥0}
    (hL : LipschitzWith L f) (θ : ℝ≥0) (hθ : 0 < θ) :
    lipschitzPreEnergy μ (f * g) ≤
      (1 + (θ : ℝ≥0∞)) * (‖f‖₊ : ℝ≥0∞) ^ 2 * lipschitzPreEnergy μ g +
        ((2 : ℝ≥0∞)⁻¹ * (1 + ((θ⁻¹ : ℝ≥0) : ℝ≥0∞)) * (L : ℝ≥0∞) ^ 2) *
          ∫⁻ x, (‖g x‖₊ : ℝ≥0∞) ^ 2 ∂μ := by
  have hp (x : X) := Metric.asymptoticLipschitz_mul_le_of_bounded hL
    (C := ‖f‖₊) (fun y => f.norm_coe_le_norm y) g x
  have hb (x : X) : Metric.asymptoticLipschitz (f * g) x ^ 2 ≤
      ((1 + (θ : ℝ≥0∞)) * (‖f‖₊ : ℝ≥0∞) ^ 2) *
          Metric.asymptoticLipschitz g x ^ 2 +
        ((1 + ((θ⁻¹ : ℝ≥0) : ℝ≥0∞)) * (L : ℝ≥0∞) ^ 2) *
          (‖g x‖₊ : ℝ≥0∞) ^ 2 := by
    have he : (⇑(f * g) : X → ℝ) = fun y => f y * g y := by ext y; rfl
    rw [he]
    have h := (pow_le_pow_left' (hp x) 2).trans (ennreal_add_sq_le_young _ _ θ hθ)
    convert h using 1
    ring
  unfold lipschitzPreEnergy
  calc
    _ ≤ (2 : ℝ≥0∞)⁻¹ * ∫⁻ x,
        ((1 + (θ : ℝ≥0∞)) * (‖f‖₊ : ℝ≥0∞) ^ 2) *
          Metric.asymptoticLipschitz g x ^ 2 +
        ((1 + ((θ⁻¹ : ℝ≥0) : ℝ≥0∞)) * (L : ℝ≥0∞) ^ 2) *
          (‖g x‖₊ : ℝ≥0∞) ^ 2 ∂μ := by
      exact mul_le_mul' le_rfl (lintegral_mono hb)
    _ = _ := by
      have hm : Measurable (fun x => ((1 + (θ : ℝ≥0∞)) * (‖f‖₊ : ℝ≥0∞) ^ 2) *
          Metric.asymptoticLipschitz g x ^ 2) :=
        measurable_const.mul ((Metric.measurable_asymptoticLipschitz g).pow_const 2)
      rw [lintegral_add_left hm _,
        lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness)]
      ring
end MeasureTheory

namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem cheegerEnergy_mulL2_le_young {μ : Measure X} (f : X →ᵇ ℝ) {L : ℝ≥0}
    (hL : LipschitzWith L f) (θ : ℝ≥0) (hθ : 0 < θ) (u : Lp ℝ 2 μ) :
    cheegerEnergy μ (f.mulL2 μ u) ≤
      (1 + (θ : ℝ≥0∞)) * (‖f‖₊ : ℝ≥0∞) ^ 2 * cheegerEnergy μ u +
        ((2 : ℝ≥0∞)⁻¹ * (1 + ((θ⁻¹ : ℝ≥0) : ℝ≥0∞)) * (L : ℝ≥0∞) ^ 2) *
          ENNReal.ofReal (‖u‖ ^ 2) := by
  by_cases hf0 : f = 0
  · subst f
    have hz : (0 : X →ᵇ ℝ).mulL2 μ = 0 := by
      apply norm_eq_zero.mp
      exact le_antisymm (by simpa using BoundedContinuousFunction.norm_mulL2_le (0 : X →ᵇ ℝ) μ)
        (norm_nonneg _)
    simp [hz]
  by_cases hu : cheegerEnergy μ u = ∞
  · simp [hu, hf0]
  obtain ⟨g, K, hK, hg, hglim, hEglim⟩ := exists_cheegerEnergy_recovery u hu
  let w : ℕ → X →ᵇ ℝ := fun n => f * g n
  have hw (n : ℕ) : MemLp (w n) 2 μ := (f.memLp_top).mul (hg n)
  have hwlim : Tendsto (fun n => (hw n).toLp (w n)) atTop (𝓝 (f.mulL2 μ u)) := by
    have h := (f.mulL2 μ).continuous.tendsto u |>.comp hglim
    convert h using 1
    funext n
    exact (BoundedContinuousFunction.mulL2_toLp f (hg n)).symm
  have hbnd (n : ℕ) : cheegerEnergy μ ((hw n).toLp (w n)) ≤
      (1 + (θ : ℝ≥0∞)) * (‖f‖₊ : ℝ≥0∞) ^ 2 * lipschitzPreEnergy μ (g n) +
        ((2 : ℝ≥0∞)⁻¹ * (1 + ((θ⁻¹ : ℝ≥0) : ℝ≥0∞)) * (L : ℝ≥0∞) ^ 2) *
          ENNReal.ofReal (‖(hg n).toLp (g n)‖ ^ 2) := by
    have h := (cheegerEnergy_le_lipschitzPreEnergy (w n)
      (BoundedContinuousFunction.lipschitzWith_mul_real hL (hK n)) (hw n)).trans
        (lipschitzPreEnergy_mul_le_young f (g n) hL θ hθ)
    rwa [(hg n).lintegral_nnnorm_sq_eq_norm_toLp_sq] at h
  have hA := (ENNReal.continuous_const_mul (a := (1 + (θ : ℝ≥0∞)) * (‖f‖₊ : ℝ≥0∞) ^ 2)
    (by finiteness)).tendsto (cheegerEnergy μ u) |>.comp hEglim
  have hB := (ENNReal.continuous_const_mul
    (a := (2 : ℝ≥0∞)⁻¹ * (1 + ((θ⁻¹ : ℝ≥0) : ℝ≥0∞)) * (L : ℝ≥0∞) ^ 2)
    (by finiteness)).tendsto (ENNReal.ofReal (‖u‖ ^ 2)) |>.comp
      ((ENNReal.continuous_ofReal.tendsto _).comp (hglim.norm.pow 2))
  exact (cheegerEnergy_le_liminf hwlim).trans
    ((liminf_le_liminf (Eventually.of_forall hbnd)).trans (hA.add hB).liminf_eq.le)
end MeasureTheory
