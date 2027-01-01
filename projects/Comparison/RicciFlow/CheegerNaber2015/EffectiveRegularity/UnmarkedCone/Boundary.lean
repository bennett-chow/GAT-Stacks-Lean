import RicciFlow.Geometry.Metric.EuclideanCone.DilationLaws
import RicciFlow.CheegerNaber2015.Stratification.ConeBallMaps

/-! # Locating a manifold center inside an unmarked truncated metric cone -/
noncomputable section
open Set Metric
namespace Metric.ConeDilations

variable {A X : Type*} [MetricSpace A] [MetricSpace X] {o : A} (P : ConeDilations o)

theorem dist_inward_self {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (q : A) :
    dist (P.dilate (1-t) (sub_pos.mpr ht1) q) q = t * dist q o := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg ht dist_nonneg)).mp
  rw [P.dist_sq, dist_self]
  ring

/-- The radial direction at a point very near the outer sphere admits no approximate
opposite within the truncated cone. This only uses the exact cone cosine identity. -/
theorem dist_inward_sq_le_of_near_boundary {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 10)
    {q y : A} (hq : dist q o ≤ 2) (hy : dist y o ≤ 2) (hq' : 2 - t / 10 ≤ dist q o) :
    dist (P.dilate (1-t) (by linarith) q) y ^ 2 ≤ dist q y ^ 2 + 5 * t ^ 2 := by
  have hr := dist_nonneg (x := q) (y := o)
  have hy' := dist_nonneg (x := y) (y := o)
  have hq2 := pow_le_pow_left₀ hr hq 2
  have hy2 := pow_le_pow_left₀ hy' hy 2
  have hgap : 4 - dist q o ^ 2 ≤ 4 * (t / 10) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hq)]
  rw [P.dist_sq]
  nlinarith only [mul_nonneg ht.le (sq_nonneg (dist q y)),
    mul_le_mul_of_nonneg_left hgap ht.le, mul_le_mul_of_nonneg_left hy2 ht.le,
    mul_le_mul_of_nonneg_left hq2 (sq_nonneg t), sq_nonneg t]

include P in
/-- If every sufficiently short displacement from the source center has an approximate
opposite, the image of the cone tip stays a uniform distance from the observation boundary. -/
theorem dist_image_vertex_le_of_opposites {p : X} {t ε : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 10)
    (he : ε ≤ t / 1000)
    (F : closedBall o 2 → closedBall p 2)
    (hd : ∀ a b, |dist (F a) (F b) - dist a b| ≤ ε)
    (hn : ∀ y, ∃ b, dist (F b) y ≤ ε)
    (hopp : ∀ x : X, dist x p ≤ 3 * t → ∃ y, dist y p ≤ (11 / 10) * dist x p ∧
      (19 / 10) * dist x p ≤ dist x y) :
    dist (F ⟨o, mem_closedBall_self (by norm_num)⟩).val p ≤ 2 - t / 20 := by
  let O : closedBall o (2 : ℝ) := ⟨o, mem_closedBall_self (by norm_num)⟩
  let B : closedBall p (2 : ℝ) := ⟨p, mem_closedBall_self (by norm_num)⟩
  obtain ⟨q, hq⟩ := hn B
  change dist (F q).val p ≤ ε at hq
  have hrad : dist q.val o ≤ 2 := q.property
  by_contra! hbad
  have hqo := (abs_le.mp (hd q O)).2
  change dist (F q).val (F O).val - dist q.val o ≤ ε at hqo
  have htri := dist_triangle (F O).val (F q).val p
  rw [dist_comm (F O).val (F q).val] at htri
  have hnear : 2 - t / 10 ≤ dist q.val o := by
    change 2 - t / 20 < dist (F O).val p at hbad
    linarith
  let a := 1 - t
  have ha : 0 < a := by dsimp [a]; linarith
  let w : closedBall o (2 : ℝ) := ⟨P.dilate a ha q.val, by
    rw [mem_closedBall, P.dist_dilate_center]
    exact (mul_le_of_le_one_left dist_nonneg (by dsimp [a]; linarith)).trans hrad⟩
  have hw : dist w.val q.val = t * dist q.val o := P.dist_inward_self ht.le (by linarith) _
  have hwd := abs_le.mp (hd w q)
  change -ε ≤ dist (F w).val (F q).val - dist w.val q.val ∧ _ at hwd
  change _ ∧ dist (F w).val (F q).val - dist w.val q.val ≤ ε at hwd
  rw [hw] at hwd
  have hx : dist (F w).val p ≤ 201 / 100 * t := by
    linarith [dist_triangle (F w).val (F q).val p, mul_le_mul_of_nonneg_left hrad ht.le]
  have hxl : 19 / 10 * t ≤ dist (F w).val p := by
    have H := dist_triangle (F w).val p (F q).val
    rw [dist_comm p (F q).val] at H
    have hr : 199 / 100 ≤ dist q.val o := by linarith
    linarith [mul_le_mul_of_nonneg_left hr ht.le]
  obtain ⟨y, hyp, hxy⟩ := hopp (F w).val (by linarith)
  let Y : closedBall p (2 : ℝ) := ⟨y, mem_closedBall.mpr (by linarith)⟩
  obtain ⟨b, hb⟩ := hn Y
  change dist (F b).val y ≤ ε at hb
  have hbd := (abs_le.mp (hd q b)).1
  change -ε ≤ dist (F q).val (F b).val - dist q.val b.val at hbd
  have hqb : dist q.val b.val ≤ 12 / 5 * t := by
    linarith [dist_triangle (F q).val p (F b).val, dist_triangle (F b).val y p,
      dist_comm p (F b).val]
  have hbw := (abs_le.mp (hd w b)).2
  change dist (F w).val (F b).val - dist w.val b.val ≤ ε at hbw
  have hwb : 7 / 2 * t ≤ dist w.val b.val := by
    linarith [dist_triangle (F w).val (F b).val y]
  have hcone : dist w.val b.val ^ 2 ≤ dist q.val b.val ^ 2 + 5 * t ^ 2 :=
    P.dist_inward_sq_le_of_near_boundary ht ht1 hrad b.property hnear
  nlinarith only [hcone, pow_le_pow_left₀ dist_nonneg hqb 2,
    pow_le_pow_left₀ (by positivity) hwb 2, sq_pos_of_pos ht]

end Metric.ConeDilations
