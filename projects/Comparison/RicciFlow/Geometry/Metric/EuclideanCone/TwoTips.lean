/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.QuadraticDilation
import Mathlib.Analysis.Normed.Lp.ProdLp

/-! Effective translations from two cone tips. The exact quadratic identity determines the
squared distance of every translated point, including negative translation parameters. -/

noncomputable section

namespace Metric.ConeDilations

variable {X : Type*} [MetricSpace X] {p q : X}

/-- Unnormalized signed linear coordinate of a point in the direction from p to q.
It vanishes at p and takes value d(p,q)² at q. -/
def axialCoordinate (p q x : X) : ℝ :=
  (dist x p ^ 2 - dist x q ^ 2 + dist p q ^ 2) / 2

@[simp] theorem axialCoordinate_left (p q : X) : axialCoordinate p q p = 0 := by
  simp [axialCoordinate]

@[simp] theorem axialCoordinate_right (p q : X) : axialCoordinate p q q = dist p q ^ 2 := by
  simp [axialCoordinate, dist_comm q p]

theorem axialCoordinate_swap (p q x : X) :
    axialCoordinate q p x = dist p q ^ 2 - axialCoordinate p q x := by
  rw [axialCoordinate, axialCoordinate, dist_comm q p]
  ring

private def step (P : ConeDilations p) (Q : ConeDilations q) (t : ℝ) (ht : 0 ≤ t) (x : X) : X :=
  P.dilate (1 + t) (by linarith) (Q.dilate (1 + t)⁻¹ (by positivity) x)

private theorem step_dist_sq (P : ConeDilations p) (Q : ConeDilations q)
    (t : ℝ) (ht : 0 ≤ t) (x y : X) :
    dist (step P Q t ht x) y ^ 2 = dist x y ^ 2 +
      2 * t * (axialCoordinate p q x - axialCoordinate p q y) + t ^ 2 * dist p q ^ 2 := by
  unfold step
  rw [P.dist_sq, Q.dist_sq, Q.dist_sq]
  unfold axialCoordinate
  field_simp [show (1 + t) ≠ 0 by linarith]
  ring

/-- Translation along the line through two tips, in units of their separation. -/
def translate (P : ConeDilations p) (Q : ConeDilations q) (t : ℝ) (x : X) : X :=
  if h : 0 ≤ t then step P Q t h x else step Q P (-t) (by linarith) x

theorem translate_dist_sq (P : ConeDilations p) (Q : ConeDilations q)
    (t : ℝ) (x y : X) :
    dist (translate P Q t x) y ^ 2 = dist x y ^ 2 +
      2 * t * (axialCoordinate p q x - axialCoordinate p q y) + t ^ 2 * dist p q ^ 2 := by
  unfold translate
  split
  · exact step_dist_sq P Q t _ x y
  · rw [step_dist_sq, axialCoordinate_swap q p, axialCoordinate_swap q p, dist_comm q p]
    ring

theorem axialCoordinate_translate (P : ConeDilations p) (Q : ConeDilations q)
    (t : ℝ) (x : X) :
    axialCoordinate p q (translate P Q t x) = axialCoordinate p q x + t * dist p q ^ 2 := by
  unfold axialCoordinate
  rw [translate_dist_sq, translate_dist_sq, axialCoordinate_left, axialCoordinate_right]
  unfold axialCoordinate
  ring

theorem dist_sq_translate_translate (P : ConeDilations p) (Q : ConeDilations q)
    (t s : ℝ) (x y : X) :
    dist (translate P Q t x) (translate P Q s y) ^ 2 = dist x y ^ 2 +
      2 * (t - s) * (axialCoordinate p q x - axialCoordinate p q y) +
        (t - s) ^ 2 * dist p q ^ 2 := by
  rw [translate_dist_sq, axialCoordinate_translate, dist_comm x (translate P Q s y),
    translate_dist_sq, dist_comm y x]
  ring

theorem translate_zero (P : ConeDilations p) (Q : ConeDilations q) (x : X) :
    translate P Q 0 x = x := by
  have h := translate_dist_sq P Q 0 x x
  simpa using h

theorem translate_add (P : ConeDilations p) (Q : ConeDilations q) (s t : ℝ) (x : X) :
    translate P Q s (translate P Q t x) = translate P Q (s + t) x := by
  apply dist_eq_zero.mp
  apply (sq_eq_zero_iff).mp
  rw [dist_sq_translate_translate, axialCoordinate_translate, translate_dist_sq, dist_self]
  ring

end Metric.ConeDilations
