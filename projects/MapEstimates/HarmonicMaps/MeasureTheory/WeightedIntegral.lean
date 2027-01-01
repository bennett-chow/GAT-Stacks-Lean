/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Differentiating bounded-argument weighted integrals

For an integrable scalar density and an essentially bounded measurable argument,
a C¹ profile can be differentiated under the integral. On a bounded parameter
neighborhood, all profile arguments lie in one compact interval, so the derivative
has an integrable uniform bound. No global boundedness or compact support of the
profile is required. The first consumer is smooth weighted Dirichlet energy.
-/

open Filter
open scoped Topology ContDiff NNReal
namespace MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A bounded measurable argument in a Lipschitz profile preserves integrability
after multiplication by an integrable scalar density. -/
theorem integrable_mul_comp_smul_of_lipschitz
    {e q : α → ℝ} (he : Integrable e μ) (hq : AEStronglyMeasurable q μ)
    {Q : ℝ} (hqbound : ∀ᵐ x ∂μ, ‖q x‖ ≤ Q)
    {φ : ℝ → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (t : ℝ) :
    Integrable (fun x => e x * φ (t * q x)) μ := by
  refine he.mul_bdd (c := (C : ℝ) * ‖t‖ * |Q| + ‖φ 0‖)
    (hφ.continuous.comp_aestronglyMeasurable (hq.const_mul t)) ?_
  filter_upwards [hqbound] with x hx
  have hl := hφ.norm_sub_le (t * q x) 0
  simp only [sub_zero, norm_mul] at hl
  calc
    ‖φ (t * q x)‖ ≤ ‖φ (t * q x) - φ 0‖ + ‖φ 0‖ := norm_le_norm_sub_add _ _
    _ ≤ (C : ℝ) * (‖t‖ * ‖q x‖) + ‖φ 0‖ := add_le_add hl le_rfl
    _ ≤ (C : ℝ) * ‖t‖ * |Q| + ‖φ 0‖ := by
      rw [← mul_assoc]
      gcongr
      exact hx.trans (le_abs_self Q)

/-- Dilating a bounded argument in a Lipschitz profile gives a Lipschitz weighted
integral, with its constant expressed in terms of the original density. -/
theorem lipschitzWith_integral_mul_comp_smul
    {e q : α → ℝ} (he : Integrable e μ) (hq : AEStronglyMeasurable q μ)
    {Q : ℝ} (hqbound : ∀ᵐ x ∂μ, ‖q x‖ ≤ Q)
    {φ : ℝ → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) :
    LipschitzWith (Real.toNNReal ((C : ℝ) * |Q| * ∫ x, ‖e x‖ ∂μ))
      (fun t : ℝ => ∫ x, e x * φ (t * q x) ∂μ) := by
  have hi (t : ℝ) := integrable_mul_comp_smul_of_lipschitz he hq hqbound hφ t
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm, ← integral_sub (hi s) (hi t), dist_eq_norm]
  have hnonneg : 0 ≤ (C : ℝ) * |Q| * ∫ x, ‖e x‖ ∂μ := by positivity
  rw [Real.coe_toNNReal _ hnonneg]
  calc
    ‖∫ x, e x * φ (s * q x) - e x * φ (t * q x) ∂μ‖ ≤
        ∫ x, ‖e x‖ * ((C : ℝ) * |Q| * ‖s - t‖) ∂μ := by
      apply norm_integral_le_of_norm_le (he.norm.mul_const _)
      filter_upwards [hqbound] with x hx
      rw [← mul_sub, norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        ‖φ (s * q x) - φ (t * q x)‖ ≤ (C : ℝ) * ‖s * q x - t * q x‖ :=
          hφ.norm_sub_le _ _
        _ = (C : ℝ) * (‖s - t‖ * ‖q x‖) := by rw [← sub_mul, norm_mul]
        _ ≤ (C : ℝ) * (‖s - t‖ * |Q|) := by
          gcongr
          exact hx.trans (le_abs_self Q)
        _ = (C : ℝ) * |Q| * ‖s - t‖ := by ring
    _ = (C : ℝ) * |Q| * (∫ x, ‖e x‖ ∂μ) * ‖s - t‖ := by
      rw [integral_mul_const]
      ring


/-- Differentiate an integrable density weighted by a dilated C¹ profile of a bounded argument. -/
theorem hasDerivAt_integral_mul_comp_smul
    {e q : α → ℝ} (he : Integrable e μ) (hq : AEStronglyMeasurable q μ)
    {Q : ℝ} (hqbound : ∀ᵐ x ∂μ, ‖q x‖ ≤ Q)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, e x * φ (s * q x) ∂μ)
      (∫ x, e x * deriv φ (t * q x) * q x ∂μ) t := by
  let M := (‖t‖ + 1) * |Q|
  have harg : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t 1, s * q x ∈ Metric.closedBall 0 M := by
    filter_upwards [hqbound] with x hx
    intro s hs
    have hs' : ‖s - t‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hs
    have hsnorm : ‖s‖ ≤ ‖t‖ + 1 := by
      have hh := norm_le_norm_sub_add s t
      linarith
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul]
    exact mul_le_mul hsnorm (hx.trans (le_abs_self Q)) (norm_nonneg _) (by positivity)
  have hφd : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℝ) M).exists_bound_of_continuousOn
    hφ.continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : ℝ) M).exists_bound_of_continuousOn
    hφd.continuousOn
  have hm (s : ℝ) : AEStronglyMeasurable (fun x => e x * φ (s * q x)) μ :=
    he.aestronglyMeasurable.mul (hφ.continuous.comp_aestronglyMeasurable (hq.const_mul s))
  have hi : Integrable (fun x => e x * φ (t * q x)) μ := by
    refine he.mul_bdd (c := C₀)
      (hφ.continuous.comp_aestronglyMeasurable (hq.const_mul t)) ?_
    filter_upwards [harg] with x hx
    exact hC₀ _ (hx t (Metric.mem_ball_self (by norm_num)))
  have hm' : AEStronglyMeasurable (fun x => e x * deriv φ (t * q x) * q x) μ :=
    (he.aestronglyMeasurable.mul (hφd.comp_aestronglyMeasurable (hq.const_mul t))).mul hq
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball t 1)
    (F := fun s x => e x * φ (s * q x)) (F' := fun s x => e x * deriv φ (s * q x) * q x)
    (bound := fun x => ‖e x‖ * |C₁| * |Q|) (Metric.ball_mem_nhds t (by norm_num))
    (Eventually.of_forall hm) hi hm' ?_ ((he.norm.mul_const |C₁|).mul_const |Q|) ?_).2
  · filter_upwards [hqbound, harg] with x hx ha
    intro s hs
    rw [norm_mul, norm_mul]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left ((hC₁ _ (ha s hs)).trans (le_abs_self C₁)) (norm_nonneg _))
      (hx.trans (le_abs_self Q)) (norm_nonneg _) (by positivity)
  · exact Eventually.of_forall fun x s _ => by
      convert ((hφ.differentiable one_ne_zero (s * q x)).hasDerivAt.comp s
        ((hasDerivAt_id s).mul_const (q x))).const_mul (e x) using 1
      · simp
      · ring
/-- A Lipschitz profile can be differentiated under a weighted integral when its derivative
exists almost everywhere at the current profile arguments. This allows corners provided
their level sets are null. -/
theorem hasDerivAt_integral_mul_comp_smul_of_lipschitz
    {e q : α → ℝ} (he : Integrable e μ) (hq : AEStronglyMeasurable q μ)
    {Q : ℝ} (hqbound : ∀ᵐ x ∂μ, ‖q x‖ ≤ Q)
    {φ : ℝ → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ)
    {φ' : α → ℝ} (hφ'm : AEStronglyMeasurable φ' μ) (t : ℝ)
    (hφ' : ∀ᵐ x ∂μ, HasDerivAt φ (φ' x) (t * q x)) :
    HasDerivAt (fun s : ℝ => ∫ x, e x * φ (s * q x) ∂μ)
      (∫ x, e x * φ' x * q x ∂μ) t := by
  have hm (s : ℝ) : AEStronglyMeasurable (fun x => e x * φ (s * q x)) μ :=
    he.aestronglyMeasurable.mul (hφ.continuous.comp_aestronglyMeasurable (hq.const_mul s))
  have hi := integrable_mul_comp_smul_of_lipschitz he hq hqbound hφ t
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (s := Set.univ)
    (F := fun s x => e x * φ (s * q x)) (F' := fun x => e x * φ' x * q x)
    (bound := fun x => ‖e x‖ * (C : ℝ) * |Q|) (by simp)
    (Eventually.of_forall hm) hi ((he.aestronglyMeasurable.mul hφ'm).mul hq) ?_
    ((he.norm.mul_const C).mul_const |Q|) ?_).2
  · filter_upwards [hqbound] with x hx
    have hqL : LipschitzWith ‖q x‖₊ (fun s : ℝ => s * q x) := by
      simpa only [smul_eq_mul, mul_comm] using (lipschitzWith_smul (q x) (β := ℝ))
    have heL : LipschitzWith ‖e x‖₊ (fun s : ℝ => e x * s) :=
      lipschitzWith_smul (e x)
    apply LipschitzWith.lipschitzOnWith
    apply (heL.comp (hφ.comp hqL)).weaken
    change ‖e x‖ * ((C : ℝ) * ‖q x‖) ≤ abs (‖e x‖ * (C : ℝ) * |Q|)
    rw [abs_of_nonneg (by positivity)]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx.trans (le_abs_self Q)) (by positivity)
  · filter_upwards [hφ'] with x hx
    convert (hx.comp t ((hasDerivAt_id t).mul_const (q x))).const_mul (e x) using 1
    · simp
    · ring
end MeasureTheory
