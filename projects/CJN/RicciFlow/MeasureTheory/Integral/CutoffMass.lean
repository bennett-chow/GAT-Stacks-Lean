/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A truncated probability weight generally has mass below one. Exact
normalization of its Gram matrix must retain this mass defect. These lemmas
isolate the analytic issue in CJN Section 8 without assuming the existence of
any geometric neck or cone approximation. -/

noncomputable section
open MeasureTheory Filter Set

namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A measurable cutoff between zero and one has integrable square. -/
theorem cutoff_square_integrable {φ : X → ℝ} (hφ : AEStronglyMeasurable φ μ)
    (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    Integrable (fun x => φ x ^ 2) μ := by
  apply (integrable_const (1 : ℝ)).mono' (hφ.pow 2)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change φ x ^ 2 ≤ 1
  nlinarith [h0 x, h1 x]

/-- Positive measure where a cutoff is below one forces a strict mass defect. -/
theorem integral_cutoff_square_lt_one {φ : X → ℝ}
    (hφ : AEStronglyMeasurable φ μ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1)
    (hdefect : 0 < μ {x | φ x < 1}) :
    (∫ x, φ x ^ 2 ∂μ) < 1 := by
  have hi := cutoff_square_integrable hφ h0 h1
  have hni : Integrable (fun x => 1 - φ x ^ 2) μ := (integrable_const 1).sub hi
  have hn : ∀ x, 0 ≤ 1 - φ x ^ 2 := fun x => by nlinarith [h0 x, h1 x]
  have hs : {x | φ x < 1} ⊆ Function.support (fun x => 1 - φ x ^ 2) := by
    intro x hx
    change φ x < 1 at hx
    have : 0 < 1 - φ x ^ 2 := by nlinarith [h0 x]
    exact this.ne'
  have hp := (integral_pos_iff_support_of_nonneg hn hni).2
    (hdefect.trans_le (measure_mono hs))
  rw [integral_sub (integrable_const 1) hi] at hp
  simpa using hp

omit [IsProbabilityMeasure μ] in
/-- The deviation from one includes both the weighted integrand error and the
weight mass defect. This identity does not require a probability measure. -/
theorem weighted_integral_sub_one {f w : X → ℝ}
    (hw : Integrable w μ) (hfw : Integrable (fun x => f x * w x) μ) :
    (∫ x, f x * w x ∂μ) - 1 =
      (∫ x, (f x - 1) * w x ∂μ) + ((∫ x, w x ∂μ) - 1) := by
  have heq : (fun x => (f x - 1) * w x) = fun x => f x * w x - w x := by
    funext x
    ring
  rw [heq, integral_sub hfw hw]
  ring

/-- An exact scalar Gram normalizer for fixed mass below one cannot be
arbitrarily close to the identity. The quantified positive gap is explicit. -/
theorem scalar_normalization_not_arbitrarily_close {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c : ℝ, c ^ 2 * m = 1 → ε < |c - 1| := by
  refine ⟨min 1 ((1 - m) / (4 * (m + 1))), lt_min zero_lt_one (by positivity), ?_⟩
  intro c hc
  by_contra! h
  have hsmall := h.trans (min_le_left _ _)
  have hgap := h.trans (min_le_right _ _)
  have habs := (abs_le.mp hsmall)
  have hpos : 0 < 4 * (m + 1) := by positivity
  have hgap' := (le_div_iff₀ hpos).mp hgap
  have hcpos : 0 ≤ c := by linarith [abs_le.mp hsmall]
  have hcupper : c ≤ 2 := by linarith
  have hdiff : |c ^ 2 - 1| ≤ 3 * |c - 1| := by
    calc
      |c ^ 2 - 1| = |c - 1| * |c + 1| := by rw [← abs_mul]; congr 1; ring
      _ ≤ |c - 1| * 3 := mul_le_mul_of_nonneg_left
        (by rw [abs_of_nonneg (by linarith)]; linarith) (abs_nonneg _)
      _ = _ := by ring
  have hmul := mul_le_mul_of_nonneg_right hdiff hm0
  have hle := le_abs_self (c ^ 2 - 1)
  nlinarith [abs_nonneg (c - 1), mul_le_mul_of_nonneg_right hle hm0]

end MeasureTheory
