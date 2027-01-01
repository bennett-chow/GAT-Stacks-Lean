/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Topology.MetricSpace.AsymptoticLipschitzMultiplier
import RicciFlow.Analysis.Sobolev.AsymptoticSlopeL2

/-!
# Pointwise product and cutoff blending estimates

For a Lipschitz multiplier, localize its coefficient at the evaluation point.
The other factor has finite asymptotic slope; this is needed at a zero multiplier.
The blend estimate preserves the cancellation of the two cutoff derivatives.
-/

noncomputable section
open Set Filter
open scoped Topology ENNReal NNReal
namespace Metric
variable {X : Type*} [PseudoMetricSpace X]

/-- Pointwise product bound when the second factor has finite asymptotic slope. -/
theorem asymptoticLipschitz_mul_le_of_finite
    {f g : X → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (x : X)
    (hg : asymptoticLipschitz g x ≠ ∞) :
    asymptoticLipschitz (fun y => f y * g y) x ≤
      (‖f x‖₊ : ℝ≥0∞) * asymptoticLipschitz g x + (‖g x‖₊ : ℝ≥0∞) * L := by
  have hb (ε : ℝ) (hε : 0 < ε) :
      asymptoticLipschitz (fun y => f y * g y) x ≤
        ENNReal.ofReal (‖f x‖ + ε) * asymptoticLipschitz g x + (‖g x‖₊ : ℝ≥0∞) * L := by
    let C : ℝ≥0 := ‖f x‖₊ + ⟨ε, hε.le⟩
    let F (y : X) := max (-(C : ℝ)) (min (C : ℝ) (f y))
    have hF : LipschitzWith L F := (hf.const_min C).const_max (-C)
    have hC (y : X) : ‖F y‖ ≤ C := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨le_max_left _ _,
        max_le (by linarith [C.coe_nonneg]) (min_le_left _ _)⟩
    have hcx : f x ∈ Ioo (-(C : ℝ)) C := by
      change -(‖f x‖ + ε) < f x ∧ f x < ‖f x‖ + ε
      rw [Real.norm_eq_abs]
      constructor
      · linarith [neg_abs_le (f x)]
      · linarith [le_abs_self (f x)]
    have hnear : F =ᶠ[𝓝 x] f := by
      filter_upwards [hf.continuous.continuousAt.eventually (Ioo_mem_nhds hcx.1 hcx.2)] with y hy
      exact (max_eq_right (by simpa only [min_eq_right hy.2.le] using hy.1.le)).trans
        (min_eq_right hy.2.le)
    have hprod : (fun y => F y * g y) =ᶠ[𝓝 x] (fun y => f y * g y) := by
      filter_upwards [hnear] with y hy
      rw [hy]
    have h := asymptoticLipschitz_mul_le_of_bounded hF hC g x
    rw [asymptoticLipschitz_congr hprod] at h
    have he : ENNReal.ofReal (‖f x‖ + ε) = (C : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal (p := C)]
      rfl
    rwa [he]
  have hlim : Tendsto (fun n : ℕ =>
      ENNReal.ofReal (‖f x‖ + 1 / (n + 1 : ℝ)) * asymptoticLipschitz g x +
        (‖g x‖₊ : ℝ≥0∞) * L) atTop
      (𝓝 ((‖f x‖₊ : ℝ≥0∞) * asymptoticLipschitz g x + (‖g x‖₊ : ℝ≥0∞) * L)) := by
    have hc : Tendsto (fun n : ℕ => ENNReal.ofReal (‖f x‖ + 1 / (n + 1 : ℝ)))
        atTop (𝓝 (‖f x‖₊ : ℝ≥0∞)) := by
      have h0 : Tendsto (fun n : ℕ => ‖f x‖ + 1 / (n + 1 : ℝ)) atTop (𝓝 ‖f x‖) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := ‖f x‖)).add tendsto_one_div_add_atTop_nhds_zero_nat
      have h := (ENNReal.continuous_ofReal.tendsto ‖f x‖).comp h0
      simpa only [Function.comp_def, add_zero, ofReal_norm, enorm_eq_nnnorm] using h
    exact (ENNReal.Tendsto.mul_const hc (Or.inr hg)).add_const _
  exact ge_of_tendsto hlim (Eventually.of_forall fun n => hb (1 / (n + 1 : ℝ)) (by positivity))

/-- Cutoff blending retains the difference of the two functions in the cutoff error. -/
theorem asymptoticLipschitz_blend_le
    {χ f g : X → ℝ} {L K J : ℝ≥0} (hχ : LipschitzWith L χ)
    (hf : LipschitzWith K f) (hg : LipschitzWith J g) (x : X) (hx : χ x ∈ Icc (0 : ℝ) 1) :
    asymptoticLipschitz (fun y => χ y * f y + (1 - χ y) * g y) x ≤
      ENNReal.ofReal (χ x) * asymptoticLipschitz f x +
        ENNReal.ofReal (1 - χ x) * asymptoticLipschitz g x +
          (‖f x - g x‖₊ : ℝ≥0∞) * L := by
  have hshift : LipschitzWith L (fun y => χ y - χ x) := by
    simpa only [add_zero] using hχ.sub (LipschitzWith.const (χ x))
  have hrest := asymptoticLipschitz_mul_le_of_finite hshift x
    (asymptoticLipschitz_ne_top (hf.sub hg) x)
  simp only [sub_self, nnnorm_zero, ENNReal.coe_zero, zero_mul, zero_add] at hrest
  have ha : (‖χ x‖₊ : ℝ≥0∞) = ENNReal.ofReal (χ x) := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_of_nonneg hx.1]
  have hb : (‖1 - χ x‖₊ : ℝ≥0∞) = ENNReal.ofReal (1 - χ x) := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_of_nonneg (sub_nonneg.mpr hx.2)]
  have hbase : asymptoticLipschitz (fun y => χ x * f y + (1 - χ x) * g y) x ≤
      ENNReal.ofReal (χ x) * asymptoticLipschitz f x +
        ENNReal.ofReal (1 - χ x) * asymptoticLipschitz g x := by
    have h := (asymptoticLipschitz_add_le _ _ x).trans
      (add_le_add (asymptoticLipschitz_comp_le (lipschitzWith_smul (χ x)) f x)
        (asymptoticLipschitz_comp_le (lipschitzWith_smul (1 - χ x)) g x))
    simpa only [ha, hb, Function.comp_def, smul_eq_mul] using h
  have he : (fun y => χ y * f y + (1 - χ y) * g y) =
      fun y => (χ x * f y + (1 - χ x) * g y) + (χ y - χ x) * (f y - g y) := by
    funext y
    ring
  rw [he]
  exact (asymptoticLipschitz_add_le _ _ x).trans (add_le_add hbase hrest)

end Metric
