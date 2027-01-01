/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! A smooth cutoff inverse and an inner weight for matrices near the identity. -/

noncomputable section

open Filter Matrix Metric Set
open scoped Topology ContDiff RealInnerProductSpace

namespace DifferentialGeometry.HorizontalLift

/-- Matrix coordinates carry the pointwise supremum norm. -/
abbrev Parameters (k : ℕ) := Fin k → Fin k → ℝ

/-- The target carries its Euclidean, rather than coordinate supremum, norm. -/
abbrev Target (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- The center for both nested cutoffs. -/
def identity (k : ℕ) : Parameters k := (1 : Matrix (Fin k) (Fin k) ℝ)

/-- The matrix acts on the Euclidean splitting target by its ordinary rows. -/
def operator (k : ℕ) : Parameters k →L[ℝ] (Target k →L[ℝ] Target k) :=
  ((Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap :
    Parameters k →ₗ[ℝ] (Target k →L[ℝ] Target k)).toContinuousLinearMap

@[simp] theorem operator_identity (k : ℕ) : operator k (identity k) = 1 :=
  (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ)).map_one

theorem operator_apply_coord {k : ℕ} (P : Parameters k) (v : Target k) (a : Fin k) :
    operator k P v a = ∑ b, P a b * v b := rfl

/-- The entrywise radius is chosen so that converting to operator norm costs at most θ. -/
def radius (k : ℕ) (θ : ℝ) : ℝ := θ / max 1 ‖operator k‖

theorem radius_pos (k : ℕ) {θ : ℝ} (hθ : 0 < θ) : 0 < radius k θ :=
  div_pos hθ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

/-- The lift cutoff vanishes past the outer matrix radius. -/
def cutoff (k : ℕ) {θ : ℝ} (hθ : 0 < θ) : ContDiffBump (identity k) :=
  ⟨radius k θ / 2, radius k θ, half_pos (radius_pos k hθ), half_lt_self (radius_pos k hθ)⟩

/-- The weight already vanishes before the lift cutoff begins to decrease. -/
def weight (k : ℕ) {θ : ℝ} (hθ : 0 < θ) : ContDiffBump (identity k) :=
  ⟨radius k θ / 8, radius k θ / 3, by positivity [radius_pos k hθ], by
    linarith [radius_pos k hθ]⟩

/-- The actual coefficient operator, extended smoothly by zero across singular matrices. -/
def coefficient (k : ℕ) {θ : ℝ} (hθ : 0 < θ) (P : Parameters k) : Target k →L[ℝ] Target k :=
  cutoff k hθ P • Ring.inverse (operator k P)

theorem norm_operator_sub_one_le {k : ℕ} {θ : ℝ} (hθ : 0 < θ) {P : Parameters k}
    (hP : P ∈ tsupport (cutoff k hθ)) : ‖operator k P - 1‖ ≤ θ := by
  have h := (cutoff k hθ).tsupport_eq ▸ hP
  have hr : ‖P - identity k‖ ≤ radius k θ := mem_closedBall_iff_norm.mp h
  rw [← operator_identity k, ← map_sub]
  apply ((operator k).le_opNorm _).trans
  calc
    _ ≤ max 1 ‖operator k‖ * radius k θ :=
      mul_le_mul (le_max_right _ _) hr (norm_nonneg _) (le_max_left 1 _ |>.trans' zero_le_one)
    _ = θ := by
      unfold radius
      field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖operator k‖))]

theorem isUnit_operator_of_mem_tsupport {k : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    {P : Parameters k} (hP : P ∈ tsupport (cutoff k hθ)) : IsUnit (operator k P) := by
  have hh : ‖1 - operator k P‖ < 1 := by
    rw [norm_sub_rev]
    exact (norm_operator_sub_one_le hθ hP).trans_lt hθ1
  simpa only [sub_sub_cancel] using! isUnit_one_sub_of_norm_lt_one hh

theorem contDiff_coefficient {k : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ContDiff ℝ ∞ (coefficient k hθ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro P
  by_cases h : P ∈ tsupport (cutoff k hθ)
  · obtain ⟨a, ha⟩ := isUnit_operator_of_mem_tsupport hθ hθ1 h
    have hi : ContDiffAt ℝ ∞ Ring.inverse (operator k P) := ha ▸ contDiffAt_ringInverse ℝ a
    exact (cutoff k hθ).contDiffAt.smul (hi.comp P (operator k).contDiff.contDiffAt)
  · apply (contDiffAt_const (c := (0 : Target k →L[ℝ] Target k))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with A hA
    simp only [coefficient, hA, Pi.zero_apply, zero_smul]

theorem hasCompactSupport_coefficient {k : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    HasCompactSupport (coefficient k hθ) := (cutoff k hθ).hasCompactSupport.smul_right

theorem cutoff_eq_one_of_mem_weight_tsupport {k : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {P : Parameters k} (hP : P ∈ tsupport (weight k hθ)) : cutoff k hθ P = 1 := by
  apply (cutoff k hθ).one_of_mem_closedBall
  rw [(weight k hθ).tsupport_eq] at hP
  apply closedBall_subset_closedBall _ hP
  change radius k θ / 3 ≤ radius k θ / 2
  linarith [radius_pos k hθ]

theorem operator_coefficient_apply_of_weight_ne_zero {k : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) {P : Parameters k} (hP : weight k hθ P ≠ 0) (v : Target k) :
    operator k P (coefficient k hθ P v) = v := by
  have h1 := cutoff_eq_one_of_mem_weight_tsupport hθ (subset_tsupport _ hP)
  have hsup : P ∈ tsupport (cutoff k hθ) := subset_tsupport _ (by
    change cutoff k hθ P ≠ 0
    simp only [h1, ne_eq, one_ne_zero, not_false_eq_true])
  have hm := Ring.mul_inverse_cancel _ (isUnit_operator_of_mem_tsupport hθ hθ1 hsup)
  rw [coefficient, h1, one_smul]
  exact DFunLike.congr_fun hm v

end DifferentialGeometry.HorizontalLift
