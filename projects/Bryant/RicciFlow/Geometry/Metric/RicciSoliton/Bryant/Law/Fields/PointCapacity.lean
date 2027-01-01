/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Smooth cutoffs at a point in four Euclidean dimensions

The cutoff equals one on the radius-`r` ball and vanishes outside the
radius-`2r` ball. Its first derivative has squared integral of order `r²`
and its first two derivatives have integrals of orders `r³` and `r²`.
These scaling estimates permit tests across a deleted orbifold center.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace BryantLaw
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

/-- The fixed smooth profile which is dilated in the punctured-ball estimates. -/
def pointProfile : ContDiffBump (0 : E₄) := ⟨1, 2, by norm_num, by norm_num⟩

/-- A cutoff supported near the deleted point at scale `r`. -/
def pointCutoff (r : ℝ) (x : E₄) : ℝ := pointProfile (r⁻¹ • x)

theorem pointCutoff_smooth (r : ℝ) : ContDiff ℝ ∞ (pointCutoff r) :=
  pointProfile.contDiff.comp (by fun_prop)

theorem pointCutoff_bounds (r : ℝ) (x : E₄) : 0 ≤ pointCutoff r x ∧ pointCutoff r x ≤ 1 :=
  ⟨pointProfile.nonneg, pointProfile.le_one⟩

theorem pointCutoff_one {r : ℝ} (hr : 0 < r) {x : E₄} (hx : ‖x‖ ≤ r) :
    pointCutoff r x = 1 := by
  apply pointProfile.one_of_mem_closedBall
  change dist (r⁻¹ • x) 0 ≤ 1
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  exact (inv_mul_le_iff₀ hr).mpr (by simpa using hx)

theorem pointCutoff_zero {r : ℝ} (hr : 0 < r) {x : E₄} (hx : 2 * r ≤ ‖x‖) :
    pointCutoff r x = 0 := by
  apply pointProfile.zero_of_le_dist
  change 2 ≤ dist (r⁻¹ • x) 0
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  exact (le_inv_mul_iff₀ hr).mpr (by simpa only [mul_comm] using hx)

theorem pointCutoff_tsupport {r : ℝ} (hr : 0 < r) :
    tsupport (pointCutoff r) ⊆ closedBall 0 (2 * r) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  change dist x 0 ≤ 2 * r
  rw [dist_zero_right]
  exact le_of_not_gt (fun h => hx (pointCutoff_zero hr h.le))

theorem pointCutoff_derivative_zero {r : ℝ} (hr : 0 < r) (k : ℕ) {x : E₄}
    (hx : x ∉ closedBall 0 (2 * r)) : iteratedFDeriv ℝ k (pointCutoff r) x = 0 := by
  by_contra h
  exact hx (pointCutoff_tsupport hr (support_iteratedFDeriv_subset k h))

/-- A single constant controls the first two derivatives pointwise at every scale. -/
theorem pointCutoff_derivative_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r →
    ∀ k ≤ 2, ∀ x : E₄, ‖iteratedFDeriv ℝ k (pointCutoff r) x‖ ≤ C / r ^ k := by
  obtain ⟨C, hC, hb⟩ := pointProfile.hasCompactSupport.exists_bound_iteratedFDeriv
    (pointProfile.contDiff : ContDiff ℝ ∞ _) 2
  refine ⟨C, hC, ?_⟩
  intro r hr k hk x
  have he := congrFun (iteratedFDeriv_comp_const_smul r⁻¹
    (pointProfile.contDiff : ContDiff ℝ k _)) x
  change iteratedFDeriv ℝ k (pointCutoff r) x = _ at he
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) k),
    inv_pow, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hb k hk _) (inv_nonneg.mpr (pow_nonneg hr.le k))

private theorem pointCutoff_integral_bound {r : ℝ} (hr : 0 < r) (k p : ℕ) (hp : 0 < p)
    {C : ℝ} (hder : ∀ x, ‖iteratedFDeriv ℝ k (pointCutoff r) x‖ ≤ C / r ^ k) :
    (∫ x : E₄, ‖iteratedFDeriv ℝ k (pointCutoff r) x‖ ^ p) ≤
      (C / r ^ k) ^ p * ((2 * r) ^ 4 * volume.real (ball (0 : E₄) 1)) := by
  let u := fun x : E₄ => ‖iteratedFDeriv ℝ k (pointCutoff r) x‖ ^ p
  have hz (x : E₄) (hx : x ∉ closedBall 0 (2 * r)) : u x = 0 := by
    simp [u, pointCutoff_derivative_zero hr k hx, hp.ne']
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := u)
    (s := closedBall 0 (2 * r)) (isCompact_closedBall _ _).measure_lt_top
    (C := (C / r ^ k) ^ p) fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ u x by dsimp [u]; positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hder x) p
  have hv := Measure.addHaar_real_closedBall volume (0 : E₄) (show 0 ≤ 2 * r by positivity)
  rw [show Module.finrank ℝ E₄ = 4 from finrank_euclideanSpace_fin] at hv
  rw [hv, Real.norm_eq_abs] at hi
  exact (le_abs_self _).trans hi

/-- Zero two-capacity of a point, with explicit first- and second-derivative
bounds for the very weak equation. -/
theorem pointCutoff_integrals : ∃ K : ℝ, 0 ≤ K ∧ ∀ {r : ℝ}, 0 < r →
    (∫ x : E₄, ‖fderiv ℝ (pointCutoff r) x‖ ^ 2) ≤ K * r ^ 2 ∧
    (∫ x : E₄, ‖fderiv ℝ (pointCutoff r) x‖) ≤ K * r ^ 3 ∧
    (∫ x : E₄, ‖iteratedFDeriv ℝ 2 (pointCutoff r) x‖) ≤ K * r ^ 2 := by
  obtain ⟨C, hC, hb⟩ := pointCutoff_derivative_bounds
  let V := volume.real (ball (0 : E₄) 1)
  refine ⟨16 * (C ^ 2 + C) * V, by dsimp [V]; positivity, ?_⟩
  intro r hr
  have h1 := pointCutoff_integral_bound hr 1 2 (by decide) (hb hr 1 (by decide))
  have h2 := pointCutoff_integral_bound hr 1 1 (by decide) (hb hr 1 (by decide))
  have h3 := pointCutoff_integral_bound hr 2 1 (by decide) (hb hr 2 (by decide))
  simp only [norm_iteratedFDeriv_one, pow_one] at h1 h2 h3
  have hv : 0 ≤ V := measureReal_nonneg
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
  all_goals
    change _ ≤ 16 * (C ^ 2 + C) * V * _
    dsimp only [V] at *
    field_simp [hr.ne']
    apply sub_nonneg.mp
    ring_nf
    positivity

end BryantLaw
