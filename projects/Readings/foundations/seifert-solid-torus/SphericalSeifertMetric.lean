import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

section
/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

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
end

section
/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

/-! # The round Hopf metric of a spherical Seifert fibration

The base is the actual round sphere of radius one-half. We obtain the
differential of its Hopf map along a real line, split squared speed into
horizontal and vertical parts, and compute the local connection curvature.
-/

set_option autoImplicit false
noncomputable section

open scoped ComplexConjugate
namespace RicciFlow.Geometrization.SphericalSeifertMetric

abbrev Plane := EuclideanSpace ℂ (Fin 2)
abbrev Ambient := EuclideanSpace ℝ (Fin 3)

/-- The scaled Hopf map has values on the radius-one-half sphere
when restricted to the unit sphere of the complex plane pair. -/
def project (z : Plane) : Ambient := (1 / 2 : ℝ) • RicciFlow.Sphere.hopfVector z

/-- First-order term in the three real coordinates of the scaled Hopf map. -/
def push (z v : Plane) : Ambient :=
  let w := v 0 * conj (z 1) + z 0 * conj (v 1)
  !₂[w.re, w.im, (conj (z 0) * v 0 - conj (z 1) * v 1).re]

/-- The unnormalized angular part of the Hopf connection. Divide by 2π
to measure turns, or leave it in radians to measure unit-sphere speed. -/
def phaseSpeed (z v : Plane) : ℝ :=
  (conj (z 0) * v 0 + conj (z 1) * v 1).im

private theorem quadratic_expansion (z v : Plane) (t : ℝ) :
    project (z + t • v) = project z + t • push z v + t ^ 2 • project v := by
  ext i
  fin_cases i <;> simp [project, push, RicciFlow.Sphere.hopfVector,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.real_smul] <;> ring

/-- The displayed three-vector is the real derivative of the actual scaled
Hopf map along each velocity at each point. -/
-- BEGIN READER hopf_projection_derivative
theorem hopf_projection_derivative (z v : Plane) :
    HasDerivAt (fun t : ℝ => project (z + t • v)) (push z v) 0 := by
  simp_rw [quadratic_expansion]
  have linear : HasDerivAt (fun t : ℝ => project z + t • push z v) (push z v) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (push z v)).const_add (project z)
  have square : HasDerivAt (fun t : ℝ => t ^ 2 • project v) 0 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).fun_pow 2).smul_const (project v)
  simpa only [add_zero] using linear.fun_add square
-- END READER hopf_projection_derivative

/-- On the unit sphere the horizontal speed in the radius-half base and
the Hopf angular speed give precisely the squared speed in the round
three-sphere. The identity even applies to ambient velocities. -/
-- BEGIN READER round_metric_split
theorem round_metric_split (z v : Plane) (unit : ‖z‖ = 1) :
    ‖push z v‖ ^ 2 + phaseSpeed z v ^ 2 = ‖v‖ ^ 2 := by
  have general : ‖push z v‖ ^ 2 + phaseSpeed z v ^ 2 = ‖z‖ ^ 2 * ‖v‖ ^ 2 := by
    simp [push, phaseSpeed, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Real.norm_eq_abs, sq_abs]
    ring
  simpa [unit] using general
-- END READER round_metric_split

/-- On the north Hopf section, this is the coefficient of the polar angle
in the period-one connection. -/
def northCoefficient (r : ℝ) : ℝ := r ^ 2 / (2 * Real.pi * (1 + r ^ 2))

/-- Its actual radial derivative is 1/π times the area factor of the
round radius-half base in stereographic polar coordinates. -/
-- BEGIN READER hopf_connection_curvature
theorem hopf_connection_curvature (r : ℝ) :
    HasDerivAt northCoefficient (r / (Real.pi * (1 + r ^ 2) ^ 2)) r := by
  have positive : 0 < 1 + r ^ 2 := by positivity
  have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_id' r).fun_pow 2
  have part : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * r) r := h.const_add 1
  have den := HasDerivAt.const_mul (2 * Real.pi) part
  unfold northCoefficient
  apply (h.div den (by positivity)).congr_deriv
  field_simp [Real.pi_ne_zero, positive.ne']
  ring
-- END READER hopf_connection_curvature

end RicciFlow.Geometrization.SphericalSeifertMetric
end

#print axioms RicciFlow.Geometrization.SphericalSeifertMetric.hopf_projection_derivative
#print axioms RicciFlow.Geometrization.SphericalSeifertMetric.round_metric_split
#print axioms RicciFlow.Geometrization.SphericalSeifertMetric.hopf_connection_curvature
