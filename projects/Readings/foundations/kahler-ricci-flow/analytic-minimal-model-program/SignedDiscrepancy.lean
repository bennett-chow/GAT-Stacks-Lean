/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.DivisorLog
import RicciFlow.Analysis.Elliptic.TracePenalty

/-! # The signed divisor terms in the Ricci inequality -/

open Filter InnerProductSpace Laplacian
open scoped Topology

namespace Real

variable {ι : Type*} [Fintype ι] {t : ℝ} {a D r : ι → ℝ}

/-- A single lower Hessian bound has different uses for the two signs.
The positive discrepancies are retained in the test function. -/
theorem signed_discrepancy (a : ι → ℝ) (cost : ∀ i, 0 ≤ D i * t)
    (lower : ∀ i, -(D i * t) ≤ r i) :
    max 0 (∑ i, a i * r i) ≤
      (∑ i, |a i| * D i) * t + ∑ i, max (a i) 0 * r i := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  have each (i) : max 0 (a i * r i) ≤ |a i| * D i * t + max (a i) 0 * r i := by
    rcases le_total 0 (a i) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, mul_assoc]
      exact max_le (by linarith [mul_le_mul_of_nonneg_left (lower i) h])
        (le_add_of_nonneg_left (mul_nonneg h (cost i)))
    rw [abs_of_nonpos h, max_eq_right h, zero_mul, add_zero, mul_assoc]
    exact max_le (mul_nonneg (neg_nonneg.mpr h) (cost i))
      (by linarith [mul_le_mul_of_nonpos_left (lower i) h])
  exact max_le (Finset.sum_nonneg fun i _ => (le_max_left _ _).trans (each i))
    (Finset.sum_le_sum fun i _ => (le_max_right _ _).trans (each i))

/-- A chart expression for a regularized logarithm. The bound D
measures curvature in the fixed reference metric. -/
def IsSectionLog (f : ℂ → ℝ) (δ D t : ℝ) : Prop :=
  ContDiffAt ℝ 2 f 0 ∧ ∃ (s : ℂ → ℂ) (φ : ℂ → ℝ),
    AnalyticAt ℂ s 0 ∧ ContDiffAt ℝ 2 φ 0 ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), f z = log (‖s z‖ ^ 2 * exp (-φ z) + δ)) ∧
    Δ φ 0 ≤ 4 * (D * t)

/-- The lower bound is independent of the positive smoothing scale. -/
theorem IsSectionLog.lower {δ B : ℝ} {f : ℂ → ℝ} (h : IsSectionLog f δ B t)
    (hd : 0 < δ) (cost : 0 ≤ B * t) : -(B * t) ≤ Δ f 0 / 4 := by
  obtain ⟨hf, s, φ, hs, hφ, eq, upper⟩ := h
  have raw := divisor_laplacian_lower hd (mul_nonneg (by norm_num) cost) hs hφ hf eq upper
  linarith

end Real
