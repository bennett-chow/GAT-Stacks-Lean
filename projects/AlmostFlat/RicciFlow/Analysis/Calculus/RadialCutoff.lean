/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SmoothCutoff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Support

/-! # Radial cutoffs with a uniform first-derivative bound

The scalar profile is the existing descending smooth cutoff. Applying it to
squared norm divided by squared radius gives a smooth cutoff on every real
inner product space. A single real constant controls the derivative in all
dimensions, and the support lies strictly inside the specified outer ball.
-/

noncomputable section
open Set Function Filter
open scoped Topology ContDiff
namespace Real

/-- The scalar cutoff derivative is supported between its two thresholds,
even though the scalar cutoff itself is one on a whole half-line. -/
theorem hasCompactSupport_fderiv_smoothCutoff {a b : ℝ} (hab : a < b) :
    HasCompactSupport (fderiv ℝ (smoothCutoff a b)) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc a b) isCompact_Icc
  intro x hx
  constructor
  · by_contra h
    have heq := smoothCutoff_eq_one hab (le_of_not_ge h)
    have hm : IsLocalMax (smoothCutoff a b) x := by
      apply Filter.Eventually.of_forall
      intro z
      simpa only [heq] using (smoothCutoff_mem_Icc a b z).2
    exact hx hm.fderiv_eq_zero
  · by_contra h
    have heq := smoothCutoff_eq_zero hab (le_of_not_ge h)
    have hm : IsLocalMin (smoothCutoff a b) x := by
      apply Filter.Eventually.of_forall
      intro z
      simpa only [heq] using (smoothCutoff_mem_Icc a b z).1
    exact hx hm.fderiv_eq_zero

private theorem exists_profile_derivative_bound : ∃ C : ℝ, 0 < C ∧
    ∀ x, ‖fderiv ℝ (smoothCutoff (1 / 4) (9 / 16)) x‖ ≤ C := by
  have hcont := (contDiff_smoothCutoff (1 / 4) (9 / 16)).continuous_fderiv (by simp)
  have hcompact := (hasCompactSupport_fderiv_smoothCutoff (by norm_num :
    (1 / 4 : ℝ) < 9 / 16)).comp_left (show ‖(0 : ℝ →L[ℝ] ℝ)‖ = 0 from norm_zero)
  obtain ⟨C, hC⟩ := hcont.norm.bddAbove_range_of_hasCompactSupport hcompact
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x => ?_⟩
  exact (hC (mem_range_self x)).trans (le_max_left _ _)

/-- A fixed numerical constant, independent of radius, vector space, and dimension. -/
def radialSmoothCutoffDerivativeConstant : ℝ :=
  2 * Classical.choose exists_profile_derivative_bound

/-- The universal radial cutoff derivative constant is strictly positive. -/
theorem radialSmoothCutoffDerivativeConstant_pos : 0 < radialSmoothCutoffDerivativeConstant :=
  mul_pos (by norm_num) (Classical.choose_spec exists_profile_derivative_bound).1

variable {E : Type*} [NormedAddCommGroup E]

/-- The smooth cutoff equal to one on the half-radius ball and vanishing
outside the three-quarter-radius ball. -/
def radialSmoothCutoff (ρ : ℝ) (x : E) : ℝ :=
  smoothCutoff (1 / 4) (9 / 16) ((ρ ^ 2)⁻¹ * ‖x‖ ^ 2)

/-- The radial cutoff is smooth at the origin as well as away from it. -/
theorem contDiff_radialSmoothCutoff [InnerProductSpace ℝ E] (ρ : ℝ) :
    ContDiff ℝ ∞ (radialSmoothCutoff (E := E) ρ) := by
  apply (contDiff_smoothCutoff (1 / 4) (9 / 16)).comp
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

/-- The radial cutoff takes values in the closed unit interval. -/
theorem radialSmoothCutoff_mem_Icc (ρ : ℝ) (x : E) : radialSmoothCutoff ρ x ∈ Icc (0 : ℝ) 1 :=
  smoothCutoff_mem_Icc _ _ _

/-- The cutoff is identically one on the closed half-radius ball. -/
theorem radialSmoothCutoff_eq_one {ρ : ℝ} (hρ : 0 < ρ) {x : E}
    (hx : x ∈ Metric.closedBall (0 : E) (ρ / 2)) : radialSmoothCutoff ρ x = 1 := by
  apply smoothCutoff_eq_one (by norm_num : (1 / 4 : ℝ) < 9 / 16)
  have hx' : ‖x‖ ≤ ρ / 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  rw [← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos hρ)]
  nlinarith [norm_nonneg x]

/-- The support lies in the three-quarter-radius ball. Its closure is
therefore a compact subset of the full radius ball in finite dimension. -/
theorem support_radialSmoothCutoff_subset {ρ : ℝ} (hρ : 0 < ρ) :
    support (radialSmoothCutoff (E := E) ρ) ⊆ Metric.ball (0 : E) (3 * ρ / 4) := by
  intro x hx
  have hq : (ρ ^ 2)⁻¹ * ‖x‖ ^ 2 < 9 / 16 := by
    by_contra h
    exact hx (smoothCutoff_eq_zero (by norm_num : (1 / 4 : ℝ) < 9 / 16) (le_of_not_gt h))
  rw [← div_eq_inv_mul, div_lt_iff₀ (sq_pos_of_pos hρ)] at hq
  simp only [Metric.mem_ball, dist_zero_right]
  nlinarith [norm_nonneg x]

/-- The full scalar differential has the uniform scale-invariant bound.
The constant is the same in every real inner product space. -/
theorem norm_fderiv_radialSmoothCutoff_le [InnerProductSpace ℝ E]
    {ρ : ℝ} (hρ : 0 < ρ) (x : E) :
    ‖fderiv ℝ (radialSmoothCutoff (E := E) ρ) x‖ ≤
      radialSmoothCutoffDerivativeConstant / ρ := by
  by_cases hz : radialSmoothCutoff ρ x = 0
  · have hm : IsLocalMin (radialSmoothCutoff (E := E) ρ) x := by
      apply Filter.Eventually.of_forall
      intro z
      simpa only [hz] using (radialSmoothCutoff_mem_Icc ρ z).1
    rw [hm.fderiv_eq_zero, norm_zero]
    exact div_nonneg radialSmoothCutoffDerivativeConstant_pos.le hρ.le
  let D := Classical.choose exists_profile_derivative_bound
  have hD : 0 < D := (Classical.choose_spec exists_profile_derivative_bound).1
  have hDb : ∀ t, ‖fderiv ℝ (smoothCutoff (1 / 4) (9 / 16)) t‖ ≤ D :=
    (Classical.choose_spec exists_profile_derivative_bound).2
  have hx : ‖x‖ ≤ ρ := by
    have hh := support_radialSmoothCutoff_subset hρ hz
    simp only [Metric.mem_ball, dist_zero_right] at hh
    linarith
  have hq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul ((ρ ^ 2)⁻¹)
  have hder := ((contDiff_smoothCutoff (1 / 4) (9 / 16)).differentiable
    (by simp) ((ρ ^ 2)⁻¹ * ‖x‖ ^ 2)).hasFDerivAt.comp x hq
  change HasFDerivAt (radialSmoothCutoff ρ) _ x at hder
  rw [hder.fderiv]
  have hqn : ‖(ρ ^ 2)⁻¹ • (2 • innerSL ℝ x)‖ = (ρ ^ 2)⁻¹ * (2 * ‖x‖) := by
    rw [show (2 : ℕ) • innerSL ℝ x = (2 : ℝ) • innerSL ℝ x by simp only [two_smul]]
    rw [norm_smul, norm_smul, innerSL_apply_norm]
    norm_num [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ρ))]
  calc
    _ ≤ ‖fderiv ℝ (smoothCutoff (1 / 4) (9 / 16)) ((ρ ^ 2)⁻¹ * ‖x‖ ^ 2)‖ *
        ‖(ρ ^ 2)⁻¹ • (2 • innerSL ℝ x)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖fderiv ℝ (smoothCutoff (1 / 4) (9 / 16)) ((ρ ^ 2)⁻¹ * ‖x‖ ^ 2)‖ *
        ((ρ ^ 2)⁻¹ * (2 * ‖x‖)) := by rw [hqn]
    _ ≤ D * ((ρ ^ 2)⁻¹ * (2 * ‖x‖)) := by gcongr; exact hDb _
    _ ≤ D * ((ρ ^ 2)⁻¹ * (2 * ρ)) := by gcongr
    _ = radialSmoothCutoffDerivativeConstant / ρ := by
      dsimp only [radialSmoothCutoffDerivativeConstant, D]
      field_simp

/-- In a proper normed space, the cutoff has compact support strictly inside
the full-radius ball. This applies in particular to every finite-dimensional
real normed space. -/
theorem hasCompactSupport_radialSmoothCutoff [ProperSpace E] {ρ : ℝ} (hρ : 0 < ρ) :
    HasCompactSupport (radialSmoothCutoff (E := E) ρ) ∧
      tsupport (radialSmoothCutoff (E := E) ρ) ⊆ Metric.ball (0 : E) ρ := by
  have hs : support (radialSmoothCutoff (E := E) ρ) ⊆
      Metric.closedBall (0 : E) (3 * ρ / 4) :=
    (support_radialSmoothCutoff_subset hρ).trans Metric.ball_subset_closedBall
  have ht := (Metric.isClosed_closedBall.closure_subset_iff).mpr hs
  refine ⟨HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs,
    ht.trans ?_⟩
  exact Metric.closedBall_subset_ball (by linarith)

end Real
