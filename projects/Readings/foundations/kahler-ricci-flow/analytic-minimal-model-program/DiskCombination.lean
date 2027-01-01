/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.DiskMaximum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Ring

/-! # Strict disk inequalities for finite convex combinations -/

open scoped ContDiff

namespace Complex

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ}

private theorem second_combination {f : ι → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (s : Finset ι) (w : ι → ℝ) :
    deriv (deriv (fun t => ∑ i ∈ s, w i * f i t)) 0 =
      ∑ i ∈ s, w i * deriv (deriv (f i)) 0 := by
  have first {g : ι → ℝ → ℝ} (hg : ∀ i, Differentiable ℝ (g i)) :
      deriv (fun t => ∑ i ∈ s, w i * g i t) = fun t => ∑ i ∈ s, w i * deriv (g i) t := by
    funext t
    rw [deriv_fun_sum (A := fun i x => w i * g i x)
      (fun i _ => (hg i t).const_mul (w i))]
    simp only [deriv_const_mul_field]
  rw [first (fun i => (hf i).differentiable (by simp)),
    first (g := fun i => deriv (f i)) (fun i =>
      ((hf i).deriv' (n := ∞)).differentiable (by simp))]

variable {g : ι → ℂ → ℝ}

/-- Differentiate twice along each real axis before adding the two
formulas. There is no derivative of an infinite average. -/
theorem diskLevi_combination (hg : ∀ i, ContDiff ℝ ∞ (g i)) (s : Finset ι) (w : ι → ℝ)
    (z : ℂ) : diskLevi (fun y => ∑ i ∈ s, w i * g i y) z =
      ∑ i ∈ s, w i * diskLevi (g i) z := by
  have line (v : ℂ) (i : ι) : ContDiff ℝ ∞ (fun t : ℝ => g i (z + t * v)) :=
    (hg i).comp (contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const))
  have hor (i : ι) : ContDiff ℝ ∞ (fun t : ℝ => g i (z + t)) := by
    simpa using line 1 i
  unfold diskLevi
  rw [second_combination hor, second_combination (line Complex.I), ← Finset.sum_add_distrib,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- At least one weight is positive, since their sum is one. -/
theorem diskLevi_combination_pos (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i ∈ s, w i = 1) {z : ℂ}
    (strict : ∀ i, 0 < diskLevi (g i) z) :
    0 < diskLevi (fun y => ∑ i ∈ s, w i * g i y) z := by
  rw [diskLevi_combination hg]
  have some : ∃ i ∈ s, 0 < w i := by
    by_contra! none
    have h := Finset.sum_nonpos (s := s) none
    linarith
  obtain ⟨i, hi, pos⟩ := some
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (strict j).le)
    ⟨i, hi, mul_pos pos (strict i)⟩

end Complex
