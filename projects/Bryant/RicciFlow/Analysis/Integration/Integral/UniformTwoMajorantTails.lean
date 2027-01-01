/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Uniform absolute tails under two integrable majorants -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
namespace RicciFlow.Analysis.Integration.Integral
variable {X A : Type*} [MeasurableSpace X]

/-- A fixed nonnegative linear combination of two integrable families with
uniform tails controls absolute integrability and tails of a third family. -/
theorem integrable_and_uniform_tails_of_two_majorants
    (μ : A → Measure X) (J : Set A) (S : ℝ → Set X) (f F H : A → X → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : ∀ t ∈ J, AEStronglyMeasurable (f t) (μ t))
    (hF : ∀ t ∈ J, Integrable (F t) (μ t))
    (hH : ∀ t ∈ J, Integrable (H t) (μ t))
    (hbound : ∀ t ∈ J, ∀ x, |f t x| ≤ a * F t x + b * H t x)
    (hFT : ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R, R₀ ≤ R → ∀ t ∈ J,
      (∫ x in S R, F t x ∂μ t) ≤ ε)
    (hHT : ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R, R₀ ≤ R → ∀ t ∈ J,
      (∫ x in S R, H t x ∂μ t) ≤ ε) :
    (∀ t ∈ J, Integrable (f t) (μ t)) ∧
    ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R, R₀ ≤ R → ∀ t ∈ J,
      (∫ x in S R, |f t x| ∂μ t) ≤ ε := by
  have hi (t : A) (ht : t ∈ J) : Integrable (f t) (μ t) := by
    apply ((hF t ht).const_mul a |>.add ((hH t ht).const_mul b)).mono' (hm t ht)
    apply Eventually.of_forall
    intro x
    change ‖f t x‖ ≤ a * F t x + b * H t x
    simpa only [Real.norm_eq_abs] using hbound t ht x
  refine ⟨hi, ?_⟩
  intro ε hε
  have hD : 0 < a + b + 1 := by linarith only [ha, hb]
  obtain ⟨R₁, hR₁, h₁⟩ := hFT (ε / (a + b + 1)) (div_pos hε hD)
  obtain ⟨R₂, _, h₂⟩ := hHT (ε / (a + b + 1)) (div_pos hε hD)
  refine ⟨max R₁ R₂, hR₁.trans_le (le_max_left _ _), ?_⟩
  intro R hR t ht
  have hle := integral_mono_ae (μ := (μ t).restrict (S R)) (hi t ht).abs.integrableOn
    (((hF t ht).const_mul a).add ((hH t ht).const_mul b)).integrableOn
    (Eventually.of_forall (hbound t ht))
  change (∫ x in S R, |f t x| ∂μ t) ≤
    ∫ x in S R, a * F t x + b * H t x ∂μ t at hle
  rw [integral_add ((hF t ht).const_mul a).integrableOn
    ((hH t ht).const_mul b).integrableOn, integral_const_mul, integral_const_mul] at hle
  have hbnd := add_le_add
    (mul_le_mul_of_nonneg_left (h₁ R ((le_max_left _ _).trans hR) t ht) ha)
    (mul_le_mul_of_nonneg_left (h₂ R ((le_max_right _ _).trans hR) t ht) hb)
  have hc : a * (ε / (a + b + 1)) + b * (ε / (a + b + 1)) ≤ ε := by
    calc
      _ = (a + b) * (ε / (a + b + 1)) := by ring
      _ ≤ (a + b + 1) * (ε / (a + b + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_pos hε hD).le
      _ = ε := mul_div_cancel₀ ε hD.ne'
  exact hle.trans (hbnd.trans hc)

end RicciFlow.Analysis.Integration.Integral
