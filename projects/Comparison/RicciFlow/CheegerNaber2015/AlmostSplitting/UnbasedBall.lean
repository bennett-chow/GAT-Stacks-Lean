/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.RemoteProjection
import RicciFlow.CheegerNaber2015.AlmostSplitting.CompactGH

/-!
# Recovering a based product approximation from unpointed GH distance

The two opposite endpoints of a Euclidean diameter force the image of the
source center into the inner half of the target ball. Translation in the
Euclidean factor then gives a based approximation on a smaller source ball.
No uniqueness of the center or length-space hypothesis is needed.
-/

noncomputable section

open Set Metric WithLp

namespace WithLp

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [PseudoMetricSpace Y]

/-- A point simultaneously close to both ends of a Euclidean diameter is
within half the radius of its midpoint, also in the transverse factor. -/
theorem dist_center_le_half_of_dist_poles_le (q : WithLp 2 (E × Y)) (y₀ : Y)
    (v : E) (hv : ‖v‖ = 1) {S : ℝ} (hS : 0 ≤ S)
    (hp : dist q (toLp 2 (S • v, y₀)) ≤ 17 * S / 16)
    (hm : dist q (toLp 2 ((-S) • v, y₀)) ≤ 17 * S / 16) :
    dist q (toLp 2 (0, y₀)) ≤ S / 2 := by
  have hplus := prod_dist_sq_eq_of_L2 q (toLp 2 (S • v, y₀))
  have hminus := prod_dist_sq_eq_of_L2 q (toLp 2 ((-S) • v, y₀))
  have hz := prod_dist_sq_eq_of_L2 q (toLp 2 (0, y₀))
  simp only [toLp_fst, toLp_snd, dist_eq_norm q.fst, norm_sub_sq_real, norm_smul, hv, mul_one,
    real_inner_smul_right, Real.norm_eq_abs, abs_neg, abs_of_nonneg hS] at hplus hminus
  simp only [toLp_fst, toLp_snd, dist_zero_right] at hz
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  nlinarith only [hplus, hminus, hz, sq_nonneg S,
    (sq_le_sq₀ dist_nonneg (by positivity)).mpr hp,
    (sq_le_sq₀ dist_nonneg (by positivity)).mpr hm]

omit [InnerProductSpace ℝ E] in
/-- Horizontal translations are isometries for the product metric. -/
theorem dist_translate_fst (a : E) (x z : WithLp 2 (E × Y)) :
    dist (toLp 2 (x.fst + a, x.snd)) (toLp 2 (z.fst + a, z.snd)) = dist x z := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [prod_dist_sq_eq_of_L2, prod_dist_sq_eq_of_L2 x z]
  simp

/-- An unbased approximation with error e on the closed S-balls supplies a
based approximation with error d on the open T-ball. The base in the
transverse factor is chosen from the image of the original center. -/
theorem exists_based_product_approximation_of_closedBall_approximation
    {X : Type*} [PseudoMetricSpace X] (p : X) (y₀ : Y) (v : E) (hv : ‖v‖ = 1)
    {S T d e : ℝ} (hT : 0 < T) (hTS : T ≤ S / 2) (he : 0 ≤ e)
    (heS : 32 * e ≤ S) (hed : 2 * e ≤ d)
    (F : closedBall p S → closedBall (toLp 2 ((0 : E), y₀)) S)
    (hdist : ∀ x y, |dist (F x) (F y) - dist x y| ≤ e)
    (hdense : ∀ z, ∃ x, dist (F x) z ≤ e) :
    ∃ (y : Y) (f : ball p T → WithLp 2 (E × Y)),
      (∀ x, x.val = p → f x = toLp 2 (0, y)) ∧
      (∀ x z, |dist (f x) (f z) - dist x z| ≤ d) ∧
      ∀ z ∈ ball (toLp 2 (0, y)) (T - d), ∃ x, dist (f x) z ≤ d := by
  have hS : 0 ≤ S := by linarith
  let o : closedBall p S := ⟨p, mem_closedBall_self hS⟩
  let q := (F o).val
  let c := toLp 2 ((0 : E), y₀)
  have hnear (z : closedBall c S) : dist q z.val ≤ 17 * S / 16 := by
    obtain ⟨x, hx⟩ := hdense z
    have hh := (abs_le.mp (hdist x o)).2
    change dist (F x).val q - dist x.val p ≤ e at hh
    change dist (F x).val z.val ≤ e at hx
    have hxp : dist x.val p ≤ S := x.property
    linarith [dist_triangle_left q z.val (F x).val]
  have haxis (a : ℝ) (ha : |a| = S) : toLp 2 (a • v, y₀) ∈ closedBall c S := by
    change dist (toLp 2 (a • v, y₀)) (toLp 2 (0, y₀)) ≤ S
    simp [dist_toLp_same_transverse, norm_smul, hv, ha]
  have hqc : dist q c ≤ S / 2 := dist_center_le_half_of_dist_poles_le q y₀ v hv hS
    (hnear ⟨_, haxis S (abs_of_nonneg hS)⟩)
    (hnear ⟨_, haxis (-S) (by rw [abs_neg, abs_of_nonneg hS])⟩)
  let inc : ball p T → closedBall p S := Set.inclusion (fun _ hx =>
    hx.le.trans (show T ≤ S by linarith))
  let f (x : ball p T) := toLp 2 (((F (inc x)).val).fst + -q.fst, ((F (inc x)).val).snd)
  refine ⟨q.snd, f, ?_, ?_, ?_⟩
  · intro x hx
    have hinc : inc x = o := Subtype.ext hx
    dsimp only [f]
    rw [hinc]
    change toLp 2 (q.fst + -q.fst, q.snd) = toLp 2 (0, q.snd)
    simp
  · intro x z
    change |dist (toLp 2 (_, _)) (toLp 2 (_, _)) - dist x z| ≤ d
    rw [dist_translate_fst (-q.fst) (F (inc x)).val (F (inc z)).val]
    exact (hdist (inc x) (inc z)).trans (by linarith)
  · intro z hz
    let w := toLp 2 (z.fst + q.fst, z.snd)
    have hback : toLp 2 (w.fst + -q.fst, w.snd) = z := by
      simp only [w, toLp_fst, toLp_snd, add_neg_cancel_right]
      rfl
    have hqback : toLp 2 (q.fst + -q.fst, q.snd) = toLp 2 (0, q.snd) := by simp
    have hwq : dist w q < T - d := by
      rw [← dist_translate_fst (-q.fst) w q, hback, hqback]
      exact hz
    have hwc : w ∈ closedBall c S := by
      change dist w c ≤ S
      linarith [dist_triangle w q c]
    obtain ⟨x, hx⟩ := hdense ⟨w, hwc⟩
    have hn := (abs_le.mp (hdist x o)).1
    change -(e : ℝ) ≤ dist (F x).val q - dist x.val p at hn
    change dist (F x).val w ≤ e at hx
    have hxp : x.val ∈ ball p T := by
      change dist x.val p < T
      linarith [dist_triangle (F x).val w q]
    refine ⟨⟨x.val, hxp⟩, ?_⟩
    change dist (toLp 2 ((F x).val.fst + -q.fst, (F x).val.snd)) z ≤ d
    rw [← hback, dist_translate_fst]
    exact hx.trans (by linarith)

end WithLp
