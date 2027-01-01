/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

/-! # Euclidean base isometries in the Nil circle-bundle model

In the symmetric central coordinate the signed area of two plane vectors
expresses the Nil connection. An orthogonal plane motion lifts by a linear
height correction. We differentiate the actual lifted curve and verify
preservation of the point-dependent squared Riemannian speed.
-/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Geometrization.EuclideanSeifertMetric

abbrev Plane := ℝ × ℝ
abbrev OrthogonalPlane := Matrix.orthogonalGroup (Fin 2) ℝ

/-- Apply the orthogonal linear part in the oriented plane coordinates. -/
def act (A : OrthogonalPlane) (p : Plane) : Plane :=
  (A.val 0 0 * p.1 + A.val 0 1 * p.2, A.val 1 0 * p.1 + A.val 1 1 * p.2)

/-- The signed area of two column vectors, in Euclidean units. -/
def area (p v : Plane) : ℝ := p.1 * v.2 - p.2 * v.1

/-- The connection applied to a tangent vector in symmetric coordinates. -/
def verticalSpeed (p v : Plane) (w : ℝ) : ℝ := w - area p v / 2

/-- Squared speed in the normalized Heisenberg metric. -/
def nilSpeedSq (p v : Plane) (w : ℝ) : ℝ :=
  v.1 ^ 2 + v.2 ^ 2 + verticalSpeed p v w ^ 2

/-- Lift a plane motion with horizontal translation b and central shift d. -/
def liftMotion (A : OrthogonalPlane) (b : Plane) (d : ℝ) (p : Plane) (z : ℝ) : Plane × ℝ :=
  (act A p + b, A.val.det * z + d + area b (act A p) / 2)

/-- The image of a curve under the lifted motion has this actual derivative. -/
-- BEGIN READER affine_lift_derivative
theorem affine_lift_derivative (A : OrthogonalPlane) (b : Plane) (d : ℝ)
    {x y z : ℝ → ℝ} {t u v w : ℝ} (hx : HasDerivAt x u t) (hy : HasDerivAt y v t)
    (hz : HasDerivAt z w t) :
    HasDerivAt (fun s => liftMotion A b d (x s, y s) (z s))
      (act A (u, v), A.val.det * w + area b (act A (u, v)) / 2) t := by
  have dx : HasDerivAt (fun s => (act A (x s, y s)).1) (act A (u, v)).1 t :=
    (hx.const_mul (A.val 0 0)).add (hy.const_mul (A.val 0 1))
  have dy : HasDerivAt (fun s => (act A (x s, y s)).2) (act A (u, v)).2 t :=
    (hx.const_mul (A.val 1 0)).add (hy.const_mul (A.val 1 1))
  have dh : HasDerivAt (fun s => area b (act A (x s, y s)) / 2) (area b (act A (u, v)) / 2) t :=
    ((dy.const_mul b.1).sub (dx.const_mul b.2)).div_const 2
  exact ((dx.add_const b.1).prodMk (dy.add_const b.2)).prodMk
    (((hz.const_mul A.val.det).add_const d).add dh)
-- END READER affine_lift_derivative

private theorem orthogonal_length (A : OrthogonalPlane) (v : Plane) :
    (act A v).1 ^ 2 + (act A v).2 ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp A.property
  have xx := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℝ => B 0 0) h
  have xy := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℝ => B 0 1) h
  have yy := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℝ => B 1 1) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at xx xy yy
  dsimp [act]
  linear_combination v.1 ^ 2 * xx + (2*v.1*v.2) * xy + v.2 ^ 2 * yy

private theorem det_sq (A : OrthogonalPlane) : A.val.det ^ 2 = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp A.property
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, pow_two] using
    congrArg Matrix.det h

private theorem area_image (A : OrthogonalPlane) (p v : Plane) :
    area (act A p) (act A v) = A.val.det * area p v := by
  simp only [area, act, Matrix.det_fin_two]
  ring

/-- Including reflections: the connection value picks up the determinant
sign, while the full squared speed is preserved at every base point. -/
-- BEGIN READER lifted_motion_isometry
theorem lifted_motion_isometry (A : OrthogonalPlane) (b p v : Plane) (d z w : ℝ) :
    let image := (liftMotion A b d p z).1
    let vertical := A.val.det * w + area b (act A v) / 2
    verticalSpeed image (act A v) vertical = A.val.det * verticalSpeed p v w ∧
      nilSpeedSq image (act A v) vertical = nilSpeedSq p v w := by
  have harea : area (act A p + b) (act A v) =
      A.val.det * area p v + area b (act A v) := by
    rw [← area_image]
    dsimp [area]
    ring
  have hturn : verticalSpeed (act A p + b) (act A v)
      (A.val.det * w + area b (act A v) / 2) = A.val.det * verticalSpeed p v w := by
    unfold verticalSpeed
    rw [harea]
    ring
  refine ⟨hturn, ?_⟩
  dsimp only [liftMotion, nilSpeedSq]
  rw [hturn, orthogonal_length, mul_pow, det_sq, one_mul]
-- END READER lifted_motion_isometry

end RicciFlow.Geometrization.EuclideanSeifertMetric

#print axioms RicciFlow.Geometrization.EuclideanSeifertMetric.affine_lift_derivative
#print axioms RicciFlow.Geometrization.EuclideanSeifertMetric.lifted_motion_isometry
