/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.External.DeGiorgi.Poincare
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # The Euclidean L1 Poincare inequality on balls of arbitrary positive radius

The pinned unit-ball inequality is rescaled with the actual Lebesgue measure.
The center is the actual average on the original ball, including dimension zero.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace DeGiorgi

private theorem integral_abs_sub_average_unitBall_le {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    (∫ x in ball 0 1, |u x - ⨍ y in ball 0 1, u y|) ≤
      CPoincVal d * ∫ x in ball 0 1, ‖fderiv ℝ u x‖ := by
  by_cases hd : d = 0
  · subst d
    have hc : u = fun _ => u 0 := funext fun x => congrArg u (Subsingleton.elim _ _)
    rw [hc, setAverage_const (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne]
    simp
  · let : NeZero d := ⟨hd⟩
    let B : Set (EuclideanSpace ℝ (Fin d)) := ball 0 1
    let v := fun x => u x - ⨍ y in B, u y
    let G := fun x => ‖fderiv ℝ u x‖
    have hv : IntegrableOn v B :=
      ((hu.continuous.sub continuous_const).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    have hG : IntegrableOn G B :=
      ((hu.continuous_fderiv (by simp)).norm.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    have hh := poincare_smooth_unitBall (p := 1) (by rfl) hu
    simp only [ENNReal.ofReal_one] at hh
    have he (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : IntegrableOn f B) :
        eLpNorm f 1 (volume.restrict B) = ENNReal.ofReal (∫ x in B, |f x|) := by
      rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm hf]
      simp only [Real.norm_eq_abs]
    change eLpNorm v 1 (volume.restrict B) ≤
      ENNReal.ofReal (CPoincVal d) * eLpNorm G 1 (volume.restrict B) at hh
    rw [he v hv, he G hG] at hh
    simp only [G, abs_of_nonneg (norm_nonneg _)] at hh
    rw [← ENNReal.ofReal_mul (C_poinc_val_pos (NeZero.pos d)).le] at hh
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
      (C_poinc_val_pos (NeZero.pos d)).le (integral_nonneg fun _ => norm_nonneg _))).mp hh

/-- The actual average on a Euclidean ball controls L1 oscillation by radius
times the integral of the actual differential norm. All dimensions are allowed. -/
theorem integral_abs_sub_average_ball_le {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    {R : ℝ} (hR : 0 < R) :
    (∫ x in ball 0 R, |u x - ⨍ y in ball 0 R, u y|) ≤
      CPoincVal d * R * ∫ x in ball 0 R, ‖fderiv ℝ u x‖ := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := ball 0 1
  let S : Set (EuclideanSpace ℝ (Fin d)) := ball 0 R
  let a := (R ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹
  have ha : 0 < a := inv_pos.mpr (pow_pos hR _)
  have hs : R • B = S := by
    rw [_root_.smul_ball hR.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hR, mul_one]
  have scale (F : EuclideanSpace ℝ (Fin d) → ℝ) :
      (∫ x in B, F (R • x)) = a * ∫ x in S, F x := by
    simpa only [hs, smul_eq_mul] using Measure.setIntegral_comp_smul_of_pos volume F B hR
  have hvol : volume.real B = a * volume.real S := by
    simpa using scale (fun _ => 1)
  have havg : (⨍ x in B, u (R • x)) = ⨍ x in S, u x := by
    rw [setAverage_eq, setAverage_eq, scale, hvol, smul_eq_mul, smul_eq_mul, mul_inv_rev]
    calc
      _ = (a⁻¹ * a) * ((volume.real S)⁻¹ * ∫ x in S, u x) := by ring
      _ = _ := by rw [inv_mul_cancel₀ ha.ne', one_mul]
  have hv : ContDiff ℝ (⊤ : ℕ∞) (fun x => u (R • x)) :=
    hu.comp (contDiff_const_smul R)
  have hh := integral_abs_sub_average_unitBall_le hv
  change (∫ x in B, |u (R • x) - ⨍ y in B, u (R • y)|) ≤
    CPoincVal d * ∫ x in B, ‖fderiv ℝ (fun y => u (R • y)) x‖ at hh
  rw [havg, scale (fun x => |u x - ⨍ y in S, u y|)] at hh
  have hd (x : EuclideanSpace ℝ (Fin d)) :
      ‖fderiv ℝ (fun y => u (R • y)) x‖ = R * ‖fderiv ℝ u (R • x)‖ := by
    rw [fderiv_comp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  simp_rw [hd] at hh
  rw [integral_const_mul, scale (fun x => ‖fderiv ℝ u x‖)] at hh
  apply (mul_le_mul_iff_right₀ ha).mp
  calc
    _ ≤ CPoincVal d * (R * (a * ∫ x in S, ‖fderiv ℝ u x‖)) := hh
    _ = _ := by ring

end DeGiorgi
