/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.HorizontalLift.Profile

/-! Uniform size and derivative estimates for the two nested matrix profiles. -/

noncomputable section

open Filter Matrix Metric Set
open scoped Topology ContDiff

namespace DifferentialGeometry.HorizontalLift

theorem operator_coefficient_apply {k : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (P : Parameters k) (v : Target k) :
    operator k P (coefficient k hθ P v) = cutoff k hθ P • v := by
  by_cases hz : cutoff k hθ P = 0
  · simp [coefficient, hz]
  have h := isUnit_operator_of_mem_tsupport hθ hθ1 (subset_tsupport _ hz)
  have hmul := DFunLike.congr_fun (Ring.mul_inverse_cancel (operator k P) h) v
  change operator k P (cutoff k hθ P • Ring.inverse (operator k P) v) = _
  rw [map_smul, show operator k P (Ring.inverse (operator k P) v) = v from hmul]

/-- The cutoff inverse has operator action norm at most 1+2θ near the identity. -/
theorem norm_coefficient_apply_le {k : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθh : θ ≤ 1 / 2)
    (P : Parameters k) (v : Target k) : ‖coefficient k hθ P v‖ ≤ (1 + 2 * θ) * ‖v‖ := by
  by_cases hz : cutoff k hθ P = 0
  · simp only [coefficient, hz, zero_smul, _root_.zero_apply, norm_zero]
    positivity
  let w := coefficient k hθ P v
  have hclose := norm_operator_sub_one_le hθ (subset_tsupport _ hz)
  have hww : ‖w - operator k P w‖ ≤ θ * ‖w‖ := by
    change ‖(1 - operator k P : Target k →L[ℝ] Target k) w‖ ≤ _
    apply ((1 - operator k P : Target k →L[ℝ] Target k).le_opNorm w).trans
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_right hclose (norm_nonneg _)
  have hT : ‖operator k P w‖ ≤ ‖v‖ := by
    rw [show operator k P w = _ from operator_coefficient_apply hθ (by linarith) P v,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (cutoff k hθ).nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff k hθ).le_one
  have htri := norm_add_le (w - operator k P w) (operator k P w)
  rw [sub_add_cancel] at htri
  have hw : (1 - θ) * ‖w‖ ≤ ‖v‖ := by linarith
  have hfac : (1 - θ) * (1 + 2 * θ) ≥ 1 := by
    nlinarith [mul_nonneg hθ.le (by linarith : 0 ≤ 1 - 2 * θ)]
  apply le_of_mul_le_mul_left (a := 1 - θ) _ (by linarith)
  rw [← mul_assoc]
  exact hw.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac (norm_nonneg v))

/-- Entrywise supremum error squared is bounded by the squared Gram errors
that occur in the definition of a splitting map. -/
theorem norm_sub_identity_sq_le (k : ℕ) (P : Parameters k) :
    ‖P - identity k‖ ^ 2 ≤ ∑ a, ∑ b, (P a b - identity k a b) ^ 2 := by
  let S := ∑ a, ∑ b, (P a b - identity k a b) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP : ‖P - identity k‖ ≤ Real.sqrt S := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro b
    have hab : (P a b - identity k a b) ^ 2 ≤ S :=
      (Finset.single_le_sum (f := fun j => (P a j - identity k a j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, (P i j - identity k i j) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))
    exact Real.le_sqrt_of_sq_le (by simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using hab)
  exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hP).trans_eq (Real.sq_sqrt hS)

/-- A single constant controls the mass lost by the inner weight using the
same elementwise squared error appearing in the splitting assumption. -/
theorem exists_one_sub_weight_le_sq_errors (k : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Parameters k,
      1 - weight k hθ P ≤ C * ∑ a, ∑ b, (P a b - identity k a b) ^ 2 := by
  let t := (weight k hθ).rIn
  have ht : 0 < t := (weight k hθ).rIn_pos
  refine ⟨(t ^ 2)⁻¹, by positivity, ?_⟩
  intro P
  by_cases h : ‖P - identity k‖ ≤ t
  · rw [(weight k hθ).one_of_mem_closedBall (mem_closedBall_iff_norm.mpr h), sub_self]
    positivity
  have hP : t ^ 2 ≤ ∑ a, ∑ b, (P a b - identity k a b) ^ 2 :=
    ((sq_le_sq₀ ht.le (norm_nonneg _)).mpr (le_of_not_ge h)).trans (norm_sub_identity_sq_le k P)
  apply (sub_le_self _ (weight k hθ).nonneg).trans
  rw [← div_eq_inv_mul, one_le_div (sq_pos_of_pos ht)]
  exact hP

/-- The first derivatives of both smooth profiles are globally bounded by a
single finite constant depending only on the rank and the cutoff parameter. -/
theorem exists_profile_derivative_bound (k : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Parameters k,
      ‖fderiv ℝ (coefficient k hθ) P‖ ≤ C ∧ ‖fderiv ℝ (weight k hθ) P‖ ≤ C := by
  have hK : ContDiff ℝ ∞ (coefficient k hθ) := contDiff_coefficient hθ hθ1
  have hq : ContDiff ℝ ∞ (weight k hθ) := (weight k hθ).contDiff
  obtain ⟨A, hA⟩ := (hK.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((hasCompactSupport_coefficient hθ).fderiv ℝ)
  obtain ⟨B, hB⟩ := (hq.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((weight k hθ).hasCompactSupport.fderiv ℝ)
  exact ⟨max 1 (max A B), (le_max_left _ _).trans_lt' zero_lt_one, fun P =>
    ⟨(hA P).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hB P).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

end DifferentialGeometry.HorizontalLift
