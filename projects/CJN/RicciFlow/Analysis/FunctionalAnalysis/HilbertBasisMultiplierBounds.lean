/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Operator norm bounds from a Hilbert basis

A bounded real operator diagonal in a Hilbert basis has norm bounded by any
uniform bound on its diagonal coefficients. The proof identifies coordinates
on the dense linear span and then uses the isometric Hilbert-basis representation.
-/

noncomputable section
open Set
open scoped ENNReal
namespace HilbertBasis
variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Uniformly bounded real diagonal coefficients bound the operator norm. -/
theorem opNorm_le_of_diagonal (b : HilbertBasis ι ℝ X) (T : X →L[ℝ] X)
    (a : ι → ℝ) (C : ℝ) (hC : 0 ≤ C) (hdiag : ∀ i, T (b i) = a i • b i)
    (ha : ∀ i, |a i| ≤ C) : ‖T‖ ≤ C := by
  classical
  have hdense : Dense (Submodule.span ℝ (Set.range b) : Set X) := by
    rw [dense_iff_closure_eq]
    change closure (Submodule.span ℝ (Set.range b) : Set X) =
      (↑(⊤ : Submodule ℝ X) : Set X)
    simpa only [Submodule.topologicalClosure_coe] using congrArg SetLike.coe b.dense_span
  have hi (i : ι) : (innerSL ℝ (b i)).comp T = a i • innerSL ℝ (b i) := by
    apply ContinuousLinearMap.ext_on hdense
    rintro _ ⟨j, rfl⟩
    change inner ℝ (b i) (T (b j)) = a i * inner ℝ (b i) (b j)
    rw [hdiag, inner_smul_right]
    have ho := (orthonormal_iff_ite.mp b.orthonormal) i j
    rw [ho]
    by_cases hij : i = j
    · subst j; simp
    · simp [hij]
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  rw [← b.repr.norm_map (T x)]
  have hcoord (i : ι) : b.repr (T x) i = a i * b.repr x i := by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    exact congrArg (fun L => L x) (hi i)
  have hnorm : ‖b.repr (T x)‖ ≤ ‖C • b.repr x‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro i
    rw [hcoord]
    change ‖a i * b.repr x i‖ ≤ ‖C * b.repr x i‖
    rw [norm_mul, norm_mul, Real.norm_eq_abs C, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)
  simpa only [norm_smul, Real.norm_eq_abs C, abs_of_nonneg hC, b.repr.norm_map] using hnorm
end HilbertBasis
