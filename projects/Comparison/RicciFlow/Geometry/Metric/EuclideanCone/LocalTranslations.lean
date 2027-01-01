/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.LocalDilations
import RicciFlow.Geometry.Metric.EuclideanCone.Equator

/-! Extending the squared-distance formula of a translation from a vertex neighborhood. -/

noncomputable section

namespace Metric.ConeDilations

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {p q x w : X} {t : ℝ}

/-- Squared distances of an axial translation, tested at all points of a set. -/
def IsAxialTranslateOn (p q : X) (t : ℝ) (x w : X) (U : Set X) : Prop :=
  ∀ y ∈ U, dist w y ^ 2 = dist x y ^ 2 +
    2*t*(axialCoordinate p q x - axialCoordinate p q y) + t^2*dist p q ^ 2

/-- Testing the squared-distance formula near the first tip determines it everywhere:
along each ray, after cancelling the quadratic terms, it is an affine identity. -/
theorem IsAxialTranslateOn.univ_of_ball (P : ConeDilations p) {r : ℝ} (hr : 0 < r)
    (h : IsAxialTranslateOn p q t x w (ball p r)) : IsAxialTranslateOn p q t x w Set.univ := by
  intro y _
  let d := r / (2 * (dist y p + 1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hprod : d * (2 * (dist y p + 1)) = r := div_mul_cancel₀ _ (by positivity)
  have hsmall : P.dilate d hd y ∈ ball p r := by
    rw [mem_ball, P.dist_dilate_center]
    nlinarith [mul_nonneg hd.le (dist_nonneg (x := y) (y := p))]
  have ha := h (P.dilate d hd y) hsmall
  have hb := h p (mem_ball_self hr)
  rw [dist_comm w (P.dilate d hd y), P.dist_sq, dist_comm y w,
    dist_comm x (P.dilate d hd y), P.dist_sq, dist_comm y x, axialCoordinate_dilate] at ha
  rw [axialCoordinate_left, sub_zero] at hb
  apply (mul_left_cancel₀ hd.ne')
  linear_combination ha - (1 - d) * hb

/-- An overlapping cone chart produces a local axial translation. The inequalities
are exactly the conditions that the input and its radial image fit in the second chart. -/
theorem exists_axialTranslateOn_closedBall (P : ConeDilations p) {R : ℝ} (hR : 0 ≤ R)
    (e : closedBall q R ≃ᵢ closedBall (EuclideanCone.vertex : EuclideanCone Y) R)
    (he : (e ⟨q, mem_closedBall_self hR⟩).val = EuclideanCone.vertex)
    (hp : p ∈ closedBall q R) (hx : x ∈ closedBall q R)
    (ht : 0 < 1 + t) (hnew : (1 + t)⁻¹ * dist x q ≤ R) :
    ∃ w, IsAxialTranslateOn p q t x w (closedBall q R) := by
  obtain ⟨v, hv⟩ := exists_dilate_on_closedBall q hR e he hx (inv_pos.mpr ht) hnew
  refine ⟨P.dilate (1 + t) ht v, fun y hy => ?_⟩
  rw [P.dist_sq, hv y hy, hv p hp]
  unfold axialCoordinate
  field_simp [ht.ne']
  ring

/-- A displacement constructed on a small rescaled ball gives a true global translation
after scaling back, since the center p is strictly inside the second chart. -/
theorem IsAxialTranslateOn.unscale_closedBall (P : ConeDilations p) {R u : ℝ}
    (hp : dist p q < R) (hu : 0 < u)
    (h : IsAxialTranslateOn p q (t * u) (P.dilate u hu x) w (closedBall q R)) :
    IsAxialTranslateOn p q t x (P.dilate u⁻¹ (inv_pos.mpr hu) w) Set.univ := by
  apply IsAxialTranslateOn.univ_of_ball P (div_pos (sub_pos.mpr hp) hu)
  intro y hy
  have hy' := (lt_div_iff₀ hu).mp (mem_ball.mp hy)
  have hsmall : P.dilate u hu y ∈ closedBall q R := by
    apply (dist_triangle _ p _).trans
    rw [P.dist_dilate_center]
    linarith
  have he := h (P.dilate u hu y) hsmall
  have hleft : dist w (P.dilate u hu y) = u * dist (P.dilate u⁻¹ (inv_pos.mpr hu) w) y := by
    rw [← P.dist_dilate_dilate hu, P.dilate_inv]
  rw [hleft, P.dist_dilate_dilate, axialCoordinate_dilate, axialCoordinate_dilate] at he
  apply (mul_left_cancel₀ (pow_ne_zero 2 hu.ne'))
  linear_combination he

end Metric.ConeDilations
