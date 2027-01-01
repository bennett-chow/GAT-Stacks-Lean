/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Ring

/-!
# The two moment comparisons for an exponential mixture

Use a probability measure after tilting by the exponential weight.
The variance calculation specializes the mean square decomposition in
Bennett Chow's RicciFlow.Analysis.Integration.MeanSquareIdentity.
This standalone proof and the exponential moment estimate use Mathlib.
They do not require a heat equation or a representation theorem.
-/

open MeasureTheory Set Function

namespace RicciFlow.Bamler

/-- The time derivative minus the squared spatial gradient in the
logarithmic comparison is a variance. -/
-- BEGIN READER entropyProfile_variance
theorem entropyProfile_variance {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : X → E} (hF : MemLp F 2 μ) :
    (∫ x, ‖F x‖ ^ 2 ∂μ) - ‖∫ y, F y ∂μ‖ ^ 2 =
      ∫ x, ‖F x - ∫ y, F y ∂μ‖ ^ 2 ∂μ := by
  let m := ∫ y, F y ∂μ
  have hi : Integrable F μ := hF.integrable (by norm_num)
  have hs : Integrable (fun x => ‖F x‖ ^ 2) μ := hF.norm.integrable_sq
  have hc : Integrable (fun x => inner ℝ m (F x)) μ := hi.const_inner m
  have expand (x : X) : ‖F x - m‖ ^ 2 =
      ‖F x‖ ^ 2 - 2 * inner ℝ m (F x) + ‖m‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  change (∫ x, ‖F x‖ ^ 2 ∂μ) - ‖m‖ ^ 2 = ∫ x, ‖F x - m‖ ^ 2 ∂μ
  simp_rw [expand]
  have hdiff : Integrable (fun x => ‖F x‖ ^ 2 - 2 * inner ℝ m (F x)) μ :=
    hs.sub (hc.const_mul 2)
  rw [integral_add hdiff (integrable_const _),
    integral_sub hs (hc.const_mul 2), integral_const_mul,
    integral_inner (𝕜 := ℝ) hi, integral_const, probReal_univ, one_smul]
  change _ = _ - 2 * inner ℝ m m + ‖m‖ ^ 2
  rw [real_inner_self_eq_norm_sq]
  ring
-- END READER entropyProfile_variance

/-- The first inequality is an equality exactly for a single frequency. -/
-- BEGIN READER entropyProfile_single_frequency_iff
theorem entropyProfile_single_frequency_iff {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : X → E} (hF : MemLp F 2 μ) :
    (∫ x, ‖F x‖ ^ 2 ∂μ) = ‖∫ y, F y ∂μ‖ ^ 2 ↔
      ∀ᵐ x ∂μ, F x = ∫ y, F y ∂μ := by
  let m := ∫ y, F y ∂μ
  have hi : Integrable (fun x => ‖F x - m‖ ^ 2) μ :=
    (hF.sub (memLp_const m)).norm.integrable_sq
  rw [← sub_eq_zero, entropyProfile_variance hF,
    integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi]
  simp [Filter.EventuallyEq, m, sub_eq_zero]
-- END READER entropyProfile_single_frequency_iff

/-- Jensen's inequality for the exponential, including the equality case.
For heat profiles use H = s times the squared length of the frequency. -/
-- BEGIN READER log_exp_moment_and_rigidity
theorem log_exp_moment_and_rigidity {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {H : X → ℝ}
    (hH : Integrable H μ) (he : Integrable (Real.exp ∘ H) μ) :
    (∫ x, H x ∂μ) ≤ Real.log (∫ x, Real.exp (H x) ∂μ) ∧
    ((∫ x, H x ∂μ) = Real.log (∫ x, Real.exp (H x) ∂μ) ↔
      ∀ᵐ x ∂μ, H x = ∫ y, H y ∂μ) := by
  have heq (hh : ∀ᵐ x ∂μ, H x = ∫ y, H y ∂μ) :
      (∫ x, Real.exp (H x) ∂μ) = Real.exp (∫ y, H y ∂μ) := by
    calc
      _ = ∫ _x : X, Real.exp (∫ y, H y ∂μ) ∂μ :=
        integral_congr_ae (hh.mono fun _ hx => congrArg Real.exp hx)
      _ = _ := by rw [integral_const, probReal_univ, one_smul]
  have hu : ∀ᵐ x ∂μ, H x ∈ (univ : Set ℝ) := Filter.Eventually.of_forall (fun _ => mem_univ _)
  have h := strictConvexOn_exp.ae_eq_const_or_map_average_lt
    Real.continuous_exp.continuousOn isClosed_univ hu hH he
  simp only [average_eq_integral] at h
  rcases h with h | h
  · have hh : ∀ᵐ x ∂μ, H x = ∫ y, H y ∂μ := h
    rw [heq hh, Real.log_exp]
    exact ⟨le_rfl, iff_of_true rfl hh⟩
  · have hlt := Real.log_lt_log (Real.exp_pos _) h
    rw [Real.log_exp] at hlt
    refine ⟨hlt.le, iff_of_false hlt.ne ?_⟩
    intro hh
    exact h.ne (heq hh).symm
-- END READER log_exp_moment_and_rigidity

end RicciFlow.Bamler
