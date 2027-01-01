/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.Kernel
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Rescaling a fixed mollifier and its first derivative moment -/

noncomputable section
open Set Metric MeasureTheory
open scoped Topology ContDiff Convolution
namespace DifferentialGeometry.HarmonicRadius
open Analysis.Sobolev

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def scaledKernel (n : ℕ) (ε : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (ε ^ n)⁻¹ * mollifier (ε⁻¹ • z)

theorem scaledKernel_smooth (ε : ℝ) : ContDiff ℝ ∞ (scaledKernel n ε) := by
  unfold scaledKernel
  have h : ContDiff ℝ ∞ (fun z : E => ε⁻¹ • z) := by fun_prop
  exact contDiff_const.mul (mollifier_smooth.comp h)

theorem scaledKernel_nonneg {ε : ℝ} (hε : 0 < ε) (z : E) : 0 ≤ scaledKernel n ε z :=
  mul_nonneg (by positivity) (mollifier_nonneg _)

theorem scaledKernel_tsupport {ε : ℝ} (hε : 0 < ε) :
    tsupport (scaledKernel n ε) ⊆ closedBall 0 ε := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  have h : ε⁻¹ • z ∈ Function.support (mollifier (d := n)) :=
    fun h => hz (by simp [scaledKernel, h])
  have h1 := mem_closedBall_zero_iff.mp (mollifier_support_subset_closedBall_one h)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)] at h1
  exact mem_closedBall_zero_iff.mpr (by simpa only [mul_one] using (inv_mul_le_iff₀ hε).mp h1)

theorem scaledKernel_compact {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (scaledKernel n ε) :=
  (isCompact_closedBall (0 : E) ε).of_isClosed_subset (isClosed_tsupport _)
    (scaledKernel_tsupport hε)

theorem integral_scaledKernel {ε : ℝ} (hε : 0 < ε) : (∫ z, scaledKernel n ε z) = 1 := by
  unfold scaledKernel
  rw [integral_const_mul, volume.integral_comp_inv_smul, mollifier_integral_eq_one]
  simp [abs_of_pos (pow_pos hε n), (pow_pos hε n).ne']

theorem fderiv_scaledKernel {ε : ℝ} (z b : E) :
    fderiv ℝ (scaledKernel n ε) z b =
      ((ε ^ n)⁻¹ * ε⁻¹) * fderiv ℝ mollifier (ε⁻¹ • z) b := by
  have hd := ((mollifier_smooth.differentiable (by simp) (ε⁻¹ • z)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).const_smul ε⁻¹)).const_mul (ε ^ n)⁻¹
  change ((fderiv ℝ (fun t : E => (ε ^ n)⁻¹ * mollifier (ε⁻¹ • t)) z) b) = _
  simp only [Function.comp_def] at hd
  rw [hd.fderiv]
  simp [mul_assoc]

theorem integral_scaledKernel_derivative_moment {ε : ℝ} (hε : 0 < ε) (b : E) :
    (∫ z, ‖fderiv ℝ (scaledKernel n ε) z b‖ * ‖z‖) =
      ∫ z, ‖fderiv ℝ mollifier z b‖ * ‖z‖ := by
  let F (z : E) := ‖fderiv ℝ mollifier z b‖ * ‖z‖
  have heq z : ‖fderiv ℝ (scaledKernel n ε) z b‖ * ‖z‖ = (ε ^ n)⁻¹ * F (ε⁻¹ • z) := by
    rw [fderiv_scaledKernel, norm_mul, Real.norm_of_nonneg (by positivity)]
    dsimp only [F]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    ring
  simp_rw [heq]
  rw [integral_const_mul, volume.integral_comp_inv_smul]
  simp [abs_of_pos (pow_pos hε n), (pow_pos hε n).ne', F]

end DifferentialGeometry.HarmonicRadius
