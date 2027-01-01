/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! # Quantitative local product bounds for actual derivatives -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Calculus

private theorem binomial_bound (m : ℕ) (p q : ℕ → ℝ) {P Q : ℝ}
    (hq0 : ∀ j, 0 ≤ q j) (hP : 0 ≤ P)
    (hp : ∀ j ≤ m, p j ≤ P) (hq : ∀ j ≤ m, q j ≤ Q) :
    (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * p j * q (m - j)) ≤
      2 ^ m * P * Q := by
  calc
    _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * P * Q := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hp j (by
          simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj))
          (Nat.cast_nonneg _))
        (hq (m - j) (Nat.sub_le _ _)) (hq0 _) (mul_nonneg (Nat.cast_nonneg _) hP)
    _ = (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ)) * P * Q := by
      rw [Finset.sum_mul, Finset.sum_mul]
    _ = _ := by
      have hc : (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ)) = 2 ^ m := by
        exact_mod_cast Nat.sum_range_choose m
      rw [hc]

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Uniform bounds on the actual jets through order m at one point give
an explicit product derivative bound on an open domain. -/
theorem norm_iteratedFDeriv_mul_le_of_jet_bounds {U : Set E} (hU : IsOpen U)
    {f g : E → ℝ} {x : E} (hx : x ∈ U) (m : ℕ)
    (hf : ContDiffOn ℝ m f U) (hg : ContDiffOn ℝ m g U)
    {P Q : ℝ} (hP : 0 ≤ P)
    (hfp : ∀ j ≤ m, ‖iteratedFDeriv ℝ j f x‖ ≤ P)
    (hgq : ∀ j ≤ m, ‖iteratedFDeriv ℝ j g x‖ ≤ Q) :
    ‖iteratedFDeriv ℝ m (fun y => f y * g y) x‖ ≤ 2 ^ m * P * Q := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hx (le_refl (m : ℕ∞ω))
  simp_rw [iteratedFDerivWithin_of_isOpen _ hU hx] at h
  exact h.trans (binomial_bound m (fun j => ‖iteratedFDeriv ℝ j f x‖)
    (fun j => ‖iteratedFDeriv ℝ j g x‖)
    (fun _ => norm_nonneg _) hP hfp hgq)

/-- The same explicit estimate applies to evaluation of an actual
continuous-linear-map-valued field on an actual vector field. -/
theorem norm_iteratedFDeriv_clm_apply_le_of_jet_bounds {U : Set E} (hU : IsOpen U)
    {f : E → F →L[ℝ] G} {g : E → F} {x : E} (hx : x ∈ U) (m : ℕ)
    (hf : ContDiffOn ℝ m f U) (hg : ContDiffOn ℝ m g U)
    {P Q : ℝ} (hP : 0 ≤ P)
    (hfp : ∀ j ≤ m, ‖iteratedFDeriv ℝ j f x‖ ≤ P)
    (hgq : ∀ j ≤ m, ‖iteratedFDeriv ℝ j g x‖ ≤ Q) :
    ‖iteratedFDeriv ℝ m (fun y => f y (g y)) x‖ ≤ 2 ^ m * P * Q := by
  have h := norm_iteratedFDerivWithin_clm_apply hf hg hU.uniqueDiffOn hx (le_refl (m : ℕ∞ω))
  simp_rw [iteratedFDerivWithin_of_isOpen _ hU hx] at h
  exact h.trans (binomial_bound m (fun j => ‖iteratedFDeriv ℝ j f x‖)
    (fun j => ‖iteratedFDeriv ℝ j g x‖)
    (fun _ => norm_nonneg _) hP hfp hgq)

end RicciFlow.Analysis.Calculus
