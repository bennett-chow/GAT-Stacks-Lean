/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The Hopf map and the angle between two complex lines -/

noncomputable section

open scoped ComplexConjugate

namespace RicciFlow.Sphere

/-- The Hopf vector before restricting to the unit sphere in complex two-space. -/
def hopfVector (z : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * (z 0 * conj (z 1)).re, 2 * (z 0 * conj (z 1)).im,
    Complex.normSq (z 0) - Complex.normSq (z 1)]

/-- The real dot product of the two Hopf vectors is determined by
the absolute value of the Hermitian pairing. -/
theorem hopfVector_inner (z w : EuclideanSpace ℂ (Fin 2)) :
    inner ℝ (hopfVector z) (hopfVector w) =
      2 * ‖inner ℂ z w‖ ^ 2 - ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
  simp [hopfVector, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two,
    RCLike.inner_apply, PiLp.norm_sq_eq_of_L2, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- The quadratic Hopf vector takes the unit three-sphere to the unit two-sphere. -/
theorem norm_hopfVector (z : EuclideanSpace ℂ (Fin 2)) : ‖hopfVector z‖ = ‖z‖ ^ 2 := by
  have h := hopfVector_inner z z
  rw [real_inner_self_eq_norm_sq, inner_self_eq_norm_sq_to_K] at h
  simp at h
  nlinarith [sq_nonneg (‖z‖), norm_nonneg (hopfVector z)]

/-- For unit vectors the spherical angle of their Hopf images is twice the
arccosine of the absolute value of their Hermitian pairing. -/
theorem angle_hopfVector (z w : EuclideanSpace ℂ (Fin 2)) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    InnerProductGeometry.angle (hopfVector z) (hopfVector w) =
      2 * Real.arccos ‖inner ℂ z w‖ := by
  have hle : ‖inner ℂ z w‖ ≤ 1 := by simpa [hz, hw] using norm_inner_le_norm z w
  rw [InnerProductGeometry.angle, hopfVector_inner, norm_hopfVector, norm_hopfVector, hz, hw]
  simp only [one_pow, one_mul, div_one]
  apply Real.arccos_eq_of_eq_cos (mul_nonneg (by norm_num) (Real.arccos_nonneg _))
  · linarith [Real.arccos_le_pi_div_two.mpr (norm_nonneg (inner ℂ z w))]
  · rw [Real.cos_two_mul, Real.cos_arccos (by linarith [norm_nonneg (inner ℂ z w)]) hle]

end RicciFlow.Sphere

