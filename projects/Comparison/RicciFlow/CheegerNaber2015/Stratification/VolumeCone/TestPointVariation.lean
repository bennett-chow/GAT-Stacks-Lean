/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.OriginalContraction

/-! Dependence of the quadratic cone identity on its test point and on metric rescaling. -/
open Set Metric
namespace DifferentialGeometry

variable {X : Type*} [PseudoMetricSpace X]

private theorem abs_dist_sq_sub_le (y z p : X) {D : ℝ} (h₁ : dist y p ≤ D) (h₂ : dist z p ≤ D) :
    |dist y p ^ 2 - dist z p ^ 2| ≤ (2*D) * dist y z := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
  rw [mul_comm]
  calc
    _ ≤ dist y z * (dist y p + dist z p) :=
      mul_le_mul_of_nonneg_right (abs_dist_sub_le y z p) (add_nonneg dist_nonneg dist_nonneg)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (by linarith : dist y p + dist z p ≤ 2*D)
      dist_nonneg).trans_eq (mul_comm _ _)

/-- On a radius-R ball the squared distance-law error is 10R-Lipschitz in the
test point, independently of the regularity of the contraction in the endpoint. -/
theorem abs_quadraticContractionError_sub_le (o : X) {P : X → X} {a R : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) {x y z : X} (hx : x ∈ closedBall o R)
    (hP : P x ∈ closedBall o R) (hy : y ∈ closedBall o R) (hz : z ∈ closedBall o R) :
    |quadraticContractionError dist o a P y x - quadraticContractionError dist o a P z x| ≤
      (10*R)*dist y z := by
  have hdiam {u w : X} (hu : u ∈ closedBall o R) (hw : w ∈ closedBall o R) : dist u w ≤ 2*R := by
    change dist u o ≤ R at hu
    change dist w o ≤ R at hw
    linarith [dist_triangle_right u w o]
  have h₁ := abs_dist_sq_sub_le y z (P x) (hdiam hy hP) (hdiam hz hP)
  have h₂ := abs_dist_sq_sub_le y z x (hdiam hy hx) (hdiam hz hx)
  have h₃ := abs_dist_sq_sub_le y z o (D := R) hy hz
  have hs : quadraticContractionError dist o a P y x - quadraticContractionError dist o a P z x =
      (dist y (P x)^2 - dist z (P x)^2) - a*(dist y x^2 - dist z x^2) -
      (1-a)*(dist y o^2 - dist z o^2) := by
    simp only [quadraticContractionError, dist_comm o y, dist_comm o z]
    ring
  rw [hs]
  apply (abs_sub _ _).trans
  apply (add_le_add_left (abs_sub _ _) _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg ha.1, abs_of_nonneg (sub_nonneg.mpr ha.2)]
  have h₂' := (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans h₂
  have h₃' := (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ha.1] : 1-a ≤ 1)).trans h₃
  linarith only [h₁, h₂', h₃']

/-- A change of length unit rescales the quadratic defect by its square. -/
theorem quadraticContractionError_scale {Y : Type*} (d : Y → Y → ℝ) (c : ℝ)
    (o : Y) (a : ℝ) (P : Y → Y) (y x : Y) :
    quadraticContractionError (fun p q => c*d p q) o a P y x =
      c^2 * quadraticContractionError d o a P y x := by
  unfold quadraticContractionError
  ring

end DifferentialGeometry
