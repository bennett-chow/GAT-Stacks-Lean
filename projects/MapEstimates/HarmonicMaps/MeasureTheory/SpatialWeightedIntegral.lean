/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.WeightedIntegral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-!
# Differentiating spatially weighted integrals

An integrable scalar density may be weighted by a C¹ function of a bounded
vector argument. Dilating that argument is differentiable under the integral,
with genuine local domination. The profile need not have compact support.
-/
open Filter
open scoped Topology ContDiff NNReal
namespace MeasureTheory
variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- Differentiate a scalar integral weighted by a C¹ spatial profile of a bounded argument. -/
theorem hasDerivAt_integral_mul_comp_smul_of_contDiff
    {e : α → ℝ} {q : α → E} (he : Integrable e μ) (hq : AEStronglyMeasurable q μ)
    {Q : ℝ} (hqbound : ∀ᵐ x ∂μ, ‖q x‖ ≤ Q)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, e x * φ (s • q x) ∂μ)
      (∫ x, e x * fderiv ℝ φ (t • q x) (q x) ∂μ) t := by
  let M := (‖t‖ + 1) * |Q|
  have harg : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t 1, s • q x ∈ Metric.closedBall 0 M := by
    filter_upwards [hqbound] with x hx
    intro s hs
    have hs' : ‖s - t‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hs
    have hsnorm : ‖s‖ ≤ ‖t‖ + 1 := by
      have hh := norm_le_norm_sub_add s t
      linarith
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
    exact mul_le_mul hsnorm (hx.trans (le_abs_self Q)) (norm_nonneg _) (by positivity)
  have hφd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : E) M).exists_bound_of_continuousOn
    hφ.continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : E) M).exists_bound_of_continuousOn
    hφd.continuousOn
  have hm (s : ℝ) : AEStronglyMeasurable (fun x => e x * φ (s • q x)) μ :=
    he.aestronglyMeasurable.mul (hφ.continuous.comp_aestronglyMeasurable (hq.const_smul s))
  have hi : Integrable (fun x => e x * φ (t • q x)) μ := by
    refine he.mul_bdd (c := C₀)
      (hφ.continuous.comp_aestronglyMeasurable (hq.const_smul t)) ?_
    filter_upwards [harg] with x hx
    exact hC₀ _ (hx t (Metric.mem_ball_self (by norm_num)))
  have hm' : AEStronglyMeasurable (fun x => e x * fderiv ℝ φ (t • q x) (q x)) μ :=
    he.aestronglyMeasurable.mul
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((hφd.comp_aestronglyMeasurable (hq.const_smul t)).prodMk hq))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball t 1)
    (F := fun s x => e x * φ (s • q x))
    (F' := fun s x => e x * fderiv ℝ φ (s • q x) (q x))
    (bound := fun x => ‖e x‖ * |C₁| * |Q|) (Metric.ball_mem_nhds t (by norm_num))
    (Eventually.of_forall hm) hi hm' ?_ ((he.norm.mul_const |C₁|).mul_const |Q|) ?_).2
  · filter_upwards [hqbound, harg] with x hx ha
    intro s hs
    rw [norm_mul]
    calc
      ‖e x‖ * ‖fderiv ℝ φ (s • q x) (q x)‖ ≤
          ‖e x‖ * (‖fderiv ℝ φ (s • q x)‖ * ‖q x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖e x‖ * (|C₁| * |Q|) := by
        gcongr
        · exact (hC₁ _ (ha s hs)).trans (le_abs_self C₁)
        · exact hx.trans (le_abs_self Q)
      _ = _ := by ring
  · exact Eventually.of_forall fun x s _ => by
      simpa only [Function.comp_def, one_smul, id_eq] using!
        ((hφ.differentiable one_ne_zero (s • q x)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).smul_const (q x))).const_mul (e x)

omit [ProperSpace E] in
/-- A Lipschitz spatial profile admits differentiation under the integral when it is
Fréchet differentiable at almost every current argument. -/
theorem hasDerivAt_integral_mul_comp_smul_of_lipschitz_of_ae_differentiable
    {e : α → ℝ} {q : α → E} (he : Integrable e μ) (hq : AEStronglyMeasurable q μ)
    {Q : ℝ} (hqbound : ∀ᵐ x ∂μ, ‖q x‖ ≤ Q)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (t : ℝ)
    (hDm : AEStronglyMeasurable (fun x => fderiv ℝ φ (t • q x) (q x)) μ)
    (hD : ∀ᵐ x ∂μ, DifferentiableAt ℝ φ (t • q x)) :
    HasDerivAt (fun s : ℝ => ∫ x, e x * φ (s • q x) ∂μ)
      (∫ x, e x * fderiv ℝ φ (t • q x) (q x) ∂μ) t := by
  have hm (s : ℝ) : AEStronglyMeasurable (fun x => e x * φ (s • q x)) μ :=
    he.aestronglyMeasurable.mul (hφ.continuous.comp_aestronglyMeasurable (hq.const_smul s))
  have hi : Integrable (fun x => e x * φ (t • q x)) μ := by
    refine he.mul_bdd (c := (C : ℝ) * ‖t‖ * |Q| + ‖φ 0‖)
      (hφ.continuous.comp_aestronglyMeasurable (hq.const_smul t)) ?_
    filter_upwards [hqbound] with x hx
    have hl := hφ.norm_sub_le (t • q x) 0
    simp only [sub_zero, norm_smul] at hl
    calc
      ‖φ (t • q x)‖ ≤ ‖φ (t • q x) - φ 0‖ + ‖φ 0‖ := norm_le_norm_sub_add _ _
      _ ≤ (C : ℝ) * (‖t‖ * ‖q x‖) + ‖φ 0‖ := add_le_add hl le_rfl
      _ ≤ (C : ℝ) * ‖t‖ * |Q| + ‖φ 0‖ := by
        rw [← mul_assoc]
        gcongr
        exact hx.trans (le_abs_self Q)
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (s := Set.univ)
    (F := fun s x => e x * φ (s • q x))
    (F' := fun x => e x * fderiv ℝ φ (t • q x) (q x))
    (bound := fun x => ‖e x‖ * (C : ℝ) * |Q|) (by simp)
    (Eventually.of_forall hm) hi (he.aestronglyMeasurable.mul hDm) ?_
    ((he.norm.mul_const C).mul_const |Q|) ?_).2
  · filter_upwards [hqbound] with x hx
    have hqL : LipschitzWith ‖q x‖₊ (fun s : ℝ => s • q x) := by
      apply LipschitzWith.of_dist_le_mul
      intro s v
      rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul]
      exact le_of_eq (mul_comm _ _)
    have heL : LipschitzWith ‖e x‖₊ (fun s : ℝ => e x * s) := lipschitzWith_smul (e x)
    apply LipschitzWith.lipschitzOnWith
    apply (heL.comp (hφ.comp hqL)).weaken
    change ‖e x‖ * ((C : ℝ) * ‖q x‖) ≤ abs (‖e x‖ * (C : ℝ) * |Q|)
    rw [abs_of_nonneg (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx.trans (le_abs_self Q)) (by positivity)
  · filter_upwards [hD] with x hx
    simpa only [Function.comp_def, one_smul, id_eq] using!
      (hx.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const (q x))).const_mul (e x)

end MeasureTheory
