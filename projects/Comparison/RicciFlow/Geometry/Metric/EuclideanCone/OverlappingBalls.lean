/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.LocalTranslations
import RicciFlow.Geometry.Metric.EuclideanCone.Splitting

/-! Exact local cone splitting from overlapping balls. A chart with the first tip
strictly inside its source extends the second tip's radial identity to the entire cone. -/

noncomputable section

open Set

namespace Metric.ConeDilations

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {p q : X}

/-- Shrink around the first tip until both the point and an arbitrarily prescribed
translation fit strictly inside the second cone chart. -/
private theorem exists_scaling_for_second_chart {R D A : ℝ}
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

theorem exists_global_translate_of_overlapping_cone_ball (P : ConeDilations p) {R : ℝ}
    (hp : dist p q < R)
    (e : closedBall q R ≃ᵢ closedBall (EuclideanCone.vertex : EuclideanCone Y) R)
    (he : (e ⟨q, mem_closedBall_self (dist_nonneg.trans hp.le)⟩).val = EuclideanCone.vertex)
    (x : X) (t : ℝ) : ∃ w : X, IsAxialTranslateOn p q t x w univ := by
  have hR : 0 ≤ R := dist_nonneg.trans hp.le
  obtain ⟨u, hu, hc, hbase, hnew⟩ := exists_scaling_for_second_chart
    (dist_nonneg (x := p) (y := q)) (dist_nonneg (x := x) (y := p)) hp t
  have hd : dist (P.dilate u hu x) q ≤ u * dist x p + dist p q := by
    simpa only [P.dist_dilate_center] using dist_triangle (P.dilate u hu x) p q
  have hv : (1 + t * u)⁻¹ * dist (P.dilate u hu x) q ≤ R := by
    rw [inv_mul_eq_div, div_le_iff₀ hc, mul_comm R]
    exact hd.trans hnew
  obtain ⟨w, hw⟩ := exists_axialTranslateOn_closedBall P hR e he hp.le (hd.trans hbase) hc hv
  exact ⟨_, hw.unscale_closedBall P hp hu⟩

/-- The metric on a ball centered at q is conical and contains the first cone tip
in its interior. This alone forces the global dilation identity around q. -/
def ofOverlappingConeBall (P : ConeDilations p) {R : ℝ} (hp : dist p q < R)
    (e : closedBall q R ≃ᵢ closedBall (EuclideanCone.vertex : EuclideanCone Y) R)
    (he : (e ⟨q, mem_closedBall_self (dist_nonneg.trans hp.le)⟩).val = EuclideanCone.vertex) :
    ConeDilations q where
  dilate c hc x := (exists_global_translate_of_overlapping_cone_ball P hp e he
    (P.dilate c hc x) (1 - c)).choose
  dist_sq c hc x y := by
    have h := (exists_global_translate_of_overlapping_cone_ball P hp e he
      (P.dilate c hc x) (1 - c)).choose_spec y (mem_univ y)
    rw [P.dist_sq, axialCoordinate_dilate] at h
    unfold axialCoordinate at h
    linear_combination h

end Metric.ConeDilations
