/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Positive-measure zero regions turn variance into a supported L2 estimate. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace RicciFlow.Analysis.Estimates

/-- Vanishing on a positive-measure subset converts variance into an L2 bound.
The zero region need not be open; all integrals use the same observation measure. -/
theorem integral_sq_le_variance_of_ae_zero_on_subset
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {S B : Set X}
    [IsFiniteMeasure (μ.restrict S)] (hBS : B ⊆ S)
    (hB : 0 < (μ B).toReal) {u : X → ℝ} (hu : MemLp u 2 (μ.restrict S))
    (hzero : u =ᵐ[μ.restrict B] 0) :
    (∫ x in S, u x ^ 2 ∂μ) ≤
      (2 * (1 + (μ S).toReal / (μ B).toReal)) *
        ∫ x in S, (u x - (∫ y in S, u y ∂μ) / (μ S).toReal) ^ 2 ∂μ := by
  let c := (∫ y in S, u y ∂μ) / (μ S).toReal
  have hiv : IntegrableOn (fun x => (u x - c) ^ 2) S μ :=
    (hu.sub (memLp_const c)).integrable_sq
  have hBvar : (∫ x in B, (u x - c) ^ 2 ∂μ) = (μ B).toReal * c ^ 2 := by
    calc
      _ = ∫ _ in B, c ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [hzero] with x hx
        simp only [hx, Pi.zero_apply, zero_sub, neg_sq]
      _ = _ := by rw [setIntegral_const, smul_eq_mul]; rfl
  have hc : c ^ 2 ≤ (∫ x in S, (u x - c) ^ 2 ∂μ) / (μ B).toReal := by
    apply (le_div_iff₀ hB).mpr
    rw [mul_comm, ← hBvar]
    exact setIntegral_mono_set hiv (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall hBS)
  have hpoint : ∫ x in S, u x ^ 2 ∂μ ≤
      ∫ x in S, (2 * (u x - c) ^ 2 + 2 * c ^ 2) ∂μ := by
    apply integral_mono hu.integrable_sq ((hiv.const_mul 2).add (integrable_const _))
    intro x
    change u x ^ 2 ≤ 2 * (u x - c) ^ 2 + 2 * c ^ 2
    nlinarith [sq_nonneg (u x - 2 * c)]
  rw [integral_add (hiv.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ] at hpoint
  calc
    (∫ x in S, u x ^ 2 ∂μ) ≤
        2 * (∫ x in S, (u x - c) ^ 2 ∂μ) + 2 * (μ S).toReal * c ^ 2 := by
      nlinarith only [hpoint]
    _ ≤ 2 * (∫ x in S, (u x - c) ^ 2 ∂μ) +
        2 * (μ S).toReal * ((∫ x in S, (u x - c) ^ 2 ∂μ) / (μ B).toReal) := by
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * (μ S).toReal by positivity))
    _ = _ := by dsimp only [c]; ring

end RicciFlow.Analysis.Estimates
