/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Elliptic.Euclidean.InteriorGradient
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Sublinear Liouville rigidity for the Euclidean blowup of a first jet -/

noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- An entire harmonic map whose oscillation is globally sublinear is constant. -/
theorem harmonic_eq_of_holder_lt_one {u : E → F} {α C : ℝ≥0}
    (hu : ContDiff ℝ 2 u) (hΔ : ∀ x, Laplacian.laplacian u x = 0)
    (hα : α < 1) (hH : HolderWith C α u) (x y : E) : u x = u y := by
  apply is_const_of_fderiv_eq_zero (hu.differentiable (by norm_num)) _ x y
  intro z
  obtain ⟨ε, hε, A, hA, hest⟩ := exists_pos_norm_fderiv_le_of_quadratic_laplacian_bound
    (V := E) (F := F)
  let w := fun t => u t - u z
  have hw : ContDiff ℝ 2 w := hu.sub contDiff_const
  have hd : fderiv ℝ w z = fderiv ℝ u z := by
    change fderiv ℝ (fun t => u t - u z) z = _
    exact fderiv_sub_const _
  have hbound (R : ℝ) (hR : 0 < R) :
      ‖fderiv ℝ u z‖ ≤ A * C * R ^ (-(1 - (α : ℝ))) := by
    have hh := hest w z R 0 (C * R ^ (α : ℝ)) hR le_rfl (by simpa using hε.le)
      hw.contDiffOn (fun t ht => by
        simpa only [w, ← dist_eq_norm] using hH.dist_le_of_le (mem_ball.mp ht).le)
      (fun t _ => by
        have hL := hu.contDiffAt.laplacian_sub (contDiffAt_const (c := u z) (x := t))
        have hz : Laplacian.laplacian w t = 0 := by
          apply hL.trans
          simp only [hΔ, laplacian_const, Pi.zero_apply, sub_zero]
        rw [hz, norm_zero, zero_mul])
    rw [hd] at hh
    rw [show -(1 - (α : ℝ)) = (α : ℝ) - 1 by ring, Real.rpow_sub_one hR.ne', ← mul_div_assoc]
    apply (le_div_iff₀ hR).2
    nlinarith only [hh]
  have ht : Tendsto (fun R : ℝ => A * C * R ^ (-(1 - (α : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop
      (show 0 < 1 - (α : ℝ) by exact sub_pos.mpr (show (α : ℝ) < 1 from hα))).const_mul (A * C)
  exact norm_le_zero_iff.mp (ge_of_tendsto ht ((eventually_gt_atTop (0 : ℝ)).mono hbound))

/-- A smooth Euclidean harmonic function with globally α-Hölder differential,
for α<1, has constant differential. -/
theorem fderiv_eq_of_harmonic_holder {u : E → F} {α C : ℝ≥0}
    (hu : ContDiff ℝ 3 u) (hΔ : ∀ x, Laplacian.laplacian u x = 0) (hα : α < 1)
    (hH : HolderWith C α (fderiv ℝ u)) (x y : E) : fderiv ℝ u x = fderiv ℝ u y := by
  apply harmonic_eq_of_holder_lt_one (hu.fderiv_right (by norm_num)) _ hα hH x y
  intro z
  rw [hu.contDiffAt.laplacian_fderiv, show Laplacian.laplacian u = 0 from funext hΔ]
  simp

end DifferentialGeometry.HarmonicRadius
