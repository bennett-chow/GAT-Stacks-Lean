/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Time transport for an integrable scalar energy -/
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace MeasureTheory

private lemma compact_weight_bound {η : ℝ → ℝ} (hc : Continuous η)
    (hs : HasCompactSupport η) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖η t‖ ≤ B := by
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 B, le_max_left _ _, fun t => ?_⟩
  by_cases ht : t ∈ tsupport η
  · exact (hB t ht).trans (le_max_right _ _)
  · simp only [image_eq_zero_of_notMem_tsupport ht, norm_zero]
    exact le_max_left _ _

private lemma bounded_mul_integrable (a f : ℝ → ℝ) (ha : Continuous a)
    {B : ℝ} (hb : ∀ t, ‖a t‖ ≤ B) (hf : Integrable f volume) :
    Integrable (fun t => a t * f t) volume := by
  apply (hf.norm.const_mul B).mono' (ha.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards with t
  simp only [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)

private lemma cutoff_quotient_bound (η : ℝ → ℝ) (hd : ∀ t, HasDerivAt η (deriv η t) t)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ t, ‖deriv η t‖ ≤ B) (h t : ℝ) :
    ‖(η (t - h) - η t) / h‖ ≤ B := by
  by_cases hh : h = 0
  · simp [hh, hB]
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := (univ : Set ℝ)) (fun r _ => (hd r).hasDerivWithinAt)
    (fun r _ => hb r) convex_univ (mem_univ t) (mem_univ (t - h))
  simp only [sub_sub_cancel_left, norm_neg] at he
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hh)]
  exact he

/-- Translating an integrable energy moves the weak time derivative onto the cutoff. -/
theorem integrable_energy_time_transport
    (f : ℝ → ℝ) (hf : Integrable f volume)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    Integrable (fun t => deriv η t * f t) volume ∧
    (∀ h : ℝ, Integrable (fun t => η t * ((f (t + h) - f t) / h)) volume) ∧
    Tendsto (fun h : ℝ => ∫ t, η t * ((f (t + h) - f t) / h))
      (𝓝[≠] 0) (𝓝 (-(∫ t, deriv η t * f t))) := by
  obtain ⟨A, _hA0, hA⟩ := compact_weight_bound hη.continuous hηc
  obtain ⟨B, hB0, hB⟩ := compact_weight_bound hη.continuous_deriv_one hηc.deriv
  have hd (t : ℝ) : HasDerivAt η (deriv η t) t :=
    (hη.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hi (h : ℝ) : Integrable (fun t => η t * f (t + h)) volume :=
    bounded_mul_integrable η _ hη.continuous hA
      ((measurePreserving_add_right volume h).integrable_comp_of_integrable hf)
  have h₀ : Integrable (fun t => η t * f t) volume :=
    bounded_mul_integrable η f hη.continuous hA hf
  have hi' (h : ℝ) : Integrable (fun t => η (t - h) * f t) volume :=
    bounded_mul_integrable _ f (hη.continuous.comp (continuous_id.sub continuous_const))
      (fun t => hA (t - h)) hf
  let G : ℝ → ℝ → ℝ := fun h t => ((η (t - h) - η t) / h) * f t
  have hG : Tendsto (fun h => ∫ t, G h t) (𝓝[≠] 0)
      (𝓝 (∫ t, -(deriv η t) * f t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => B * ‖f t‖)
    · filter_upwards with h
      have hc : Continuous (fun t : ℝ => η (t - h) - η t) :=
        (hη.continuous.comp (continuous_id.sub continuous_const)).sub hη.continuous
      exact (hc.div_const h).aestronglyMeasurable.mul hf.aestronglyMeasurable
    · filter_upwards with h
      filter_upwards with t
      change ‖((η (t - h) - η t) / h) * f t‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (cutoff_quotient_bound η hd hB0 hB h t) (norm_nonneg _)
    · exact hf.norm.const_mul B
    · filter_upwards with t
      have ht : HasDerivAt (fun r => η (t - r)) (-deriv η t) 0 := by
        simpa only [Function.comp_def, sub_zero, sub_self, zero_sub, mul_neg, mul_one] using
          (hd (t - 0)).comp 0 ((hasDerivAt_const 0 t).sub (hasDerivAt_id 0))
      simpa only [G, zero_add, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
        using ht.tendsto_slope_zero.mul_const (f t)
  have hraw (h : ℝ) : (∫ t, η t * ((f (t + h) - f t) / h)) = ∫ t, G h t := by
    have hshift : (∫ t, η t * f (t + h)) = ∫ t, η (t - h) * f t := by
      calc
        _ = ∫ t, η (t + -h) * f ((t + -h) + h) :=
          (integral_add_right_eq_self (fun t => η t * f (t + h)) (-h)).symm
        _ = _ := by simp only [← sub_eq_add_neg, sub_add_cancel]
    calc
      _ = ((∫ t, η t * f (t + h)) - ∫ t, η t * f t) / h := by
        rw [← integral_sub (hi h) h₀, ← integral_div]
        apply integral_congr_ae
        filter_upwards with t
        ring
      _ = ((∫ t, η (t - h) * f t) - ∫ t, η t * f t) / h := by rw [hshift]
      _ = ∫ t, G h t := by
        rw [← integral_sub (hi' h) h₀, ← integral_div]
        apply integral_congr_ae
        filter_upwards with t
        dsimp only [G]
        ring
  refine ⟨bounded_mul_integrable _ f hη.continuous_deriv_one hB hf, ?_, ?_⟩
  · intro h
    apply ((hi h).sub h₀).div_const h |>.congr
    filter_upwards with t
    simp only [Pi.sub_apply]
    ring
  · have htarget : (∫ t, -(deriv η t) * f t) = -(∫ t, deriv η t * f t) := by
      simp only [neg_mul, integral_neg]
    rw [htarget] at hG
    exact hG.congr' (Eventually.of_forall (fun h => (hraw h).symm))

end MeasureTheory
