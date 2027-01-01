/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.OverlappingBalls

/-! A local chart into any space with the quadratic cone dilation law transports
that law to an overlapping center. The target need not already be presented
as a cone over a specified link. The original global cone law extends the
local identities along rays. -/

noncomputable section
open Set
namespace Metric.ConeDilations
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {p q x : X} {t : ℝ}

/-- A local cone chart on a closed ball produces the radial image when both the old
and the new radius fit, and fixes its squared distances to every point in the ball. -/
theorem exists_dilate_on_closedBall_of_dilations (q : X) {o : Y}
    (Q : ConeDilations o) {R : ℝ} (hR : 0 ≤ R)
    (e : closedBall q R ≃ᵢ closedBall o R)
    (he : (e ⟨q, mem_closedBall_self hR⟩).val = o)
    {x : X} (hx : x ∈ closedBall q R) {c : ℝ} (hc : 0 < c) (hcx : c * dist x q ≤ R) :
    ∃ w : X, ∀ y ∈ closedBall q R, dist w y ^ 2 = c * dist x y ^ 2 +
      (c ^ 2 - c) * dist x q ^ 2 + (1 - c) * dist y q ^ 2 := by
  let xx : closedBall q R := ⟨x, hx⟩
  have hrad (y : closedBall q R) : dist (e y).val o = dist y.val q := by
    calc
      _ = dist (e y).val (e ⟨q, mem_closedBall_self hR⟩).val := congrArg (dist (e y).val) he.symm
      _ = _ := e.dist_eq y ⟨q, mem_closedBall_self hR⟩
  let w := Q.dilate c hc (e xx).val
  have hw : w ∈ closedBall o R := by
    change dist (Q.dilate c hc (e xx).val) o ≤ R
    rw [Q.dist_dilate_center, hrad]
    exact hcx
  refine ⟨(e.symm ⟨w, hw⟩).val, fun y hy => ?_⟩
  let yy : closedBall q R := ⟨y, hy⟩
  have hd : dist (e.symm ⟨w, hw⟩).val y = dist w (e yy).val := by
    change dist (e.symm ⟨w, hw⟩) yy = dist (⟨w, hw⟩ : closedBall _ R) (e yy)
    rw [← e.dist_eq, e.apply_symm_apply]
  rw [hd]
  change dist (Q.dilate c hc (e xx).val) (e yy).val ^ 2 = _
  rw [Q.dist_sq, hrad, hrad, show dist (e xx).val (e yy).val = dist x y from e.dist_eq _ _]

/-- An overlapping cone chart produces a local axial translation. The inequalities
are exactly the conditions that the input and its radial image fit in the second chart. -/
theorem exists_axialTranslateOn_closedBall_of_dilations (P : ConeDilations p)
    {o : Y} (Q : ConeDilations o) {R : ℝ} (hR : 0 ≤ R)
    (e : closedBall q R ≃ᵢ closedBall o R)
    (he : (e ⟨q, mem_closedBall_self hR⟩).val = o)
    (hp : p ∈ closedBall q R) (hx : x ∈ closedBall q R)
    (ht : 0 < 1 + t) (hnew : (1 + t)⁻¹ * dist x q ≤ R) :
    ∃ w, IsAxialTranslateOn p q t x w (closedBall q R) := by
  obtain ⟨v, hv⟩ := exists_dilate_on_closedBall_of_dilations q Q hR e he hx (inv_pos.mpr ht) hnew
  refine ⟨P.dilate (1 + t) ht v, fun y hy => ?_⟩
  rw [P.dist_sq, hv y hy, hv p hp]
  unfold axialCoordinate
  field_simp [ht.ne']
  ring

/-- Shrink around the first tip until both the point and an arbitrarily prescribed
translation fit strictly inside the second cone chart. -/
private theorem exists_scaling_for_radial_chart {R D A : ℝ}
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hR : D < R) (t : ℝ) :
    ∃ u > 0, 0 < 1 + t * u ∧ u * A + D ≤ R ∧ u * A + D ≤ (1 + t * u) * R := by
  let B := A + |t| * R + 1
  have hR0 := hD.trans_lt hR
  have hB : 0 < B := by dsimp [B]; positivity
  let u := (R-D)/(2 * B)
  have hu : 0 < u := div_pos (sub_pos.mpr hR) (by positivity)
  have he : u * (2 * B) = R-D := div_mul_cancel₀ _ (by positivity)
  dsimp only [B] at he
  have hab : 0 ≤ u * (|t| * R) := by positivity
  have htt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (neg_abs_le t) hu.le) hR0.le
  have h₁ : u * A + D < R := by linarith only [he, hab, hu, hR]
  have h₂ : u * A + D < (1 + t * u) * R := by nlinarith only [he, htt, hR, hu]
  have hpos : 0 < (1 + t * u) * R := (add_nonneg (mul_nonneg hu.le hA) hD).trans_lt h₂
  exact ⟨u, hu, (mul_pos_iff_of_pos_right hR0).mp hpos, h₁.le, h₂.le⟩

theorem exists_global_translate_of_overlapping_radial_ball (P : ConeDilations p)
    {o : Y} (Q : ConeDilations o) {R : ℝ}
    (hp : dist p q < R)
    (e : closedBall q R ≃ᵢ closedBall o R)
    (he : (e ⟨q, mem_closedBall_self (dist_nonneg.trans hp.le)⟩).val = o)
    (x : X) (t : ℝ) : ∃ w : X, IsAxialTranslateOn p q t x w univ := by
  have hR : 0 ≤ R := dist_nonneg.trans hp.le
  obtain ⟨u, hu, hc, hbase, hnew⟩ := exists_scaling_for_radial_chart
    (dist_nonneg (x := p) (y := q)) (dist_nonneg (x := x) (y := p)) hp t
  have hd : dist (P.dilate u hu x) q ≤ u * dist x p + dist p q := by
    simpa only [P.dist_dilate_center] using dist_triangle (P.dilate u hu x) p q
  have hv : (1 + t * u)⁻¹ * dist (P.dilate u hu x) q ≤ R := by
    rw [inv_mul_eq_div, div_le_iff₀ hc, mul_comm R]
    exact hd.trans hnew
  obtain ⟨w, hw⟩ := exists_axialTranslateOn_closedBall_of_dilations P Q hR e he hp.le
    (hd.trans hbase) hc hv
  exact ⟨_, hw.unscale_closedBall P hp hu⟩

/-- A based ball chart into a space with a global quadratic radial law,
whose source contains the original cone tip in its interior, forces the global
quadratic dilation identity around the new center. -/
def ofOverlappingRadialBall (P : ConeDilations p) {o : Y} (Q : ConeDilations o)
    {R : ℝ} (hp : dist p q < R)
    (e : closedBall q R ≃ᵢ closedBall o R)
    (he : (e ⟨q, mem_closedBall_self (dist_nonneg.trans hp.le)⟩).val = o) :
    ConeDilations q where
  dilate c hc x := (exists_global_translate_of_overlapping_radial_ball P Q hp e he
    (P.dilate c hc x) (1 - c)).choose
  dist_sq c hc x y := by
    have h := (exists_global_translate_of_overlapping_radial_ball P Q hp e he
      (P.dilate c hc x) (1 - c)).choose_spec y (mem_univ y)
    rw [P.dist_sq, axialCoordinate_dilate] at h
    unfold axialCoordinate at h
    linear_combination h

end Metric.ConeDilations
