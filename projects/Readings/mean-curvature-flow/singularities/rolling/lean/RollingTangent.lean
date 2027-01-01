/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a Type I bound and tangent balls to a smooth tangent flow

Checks at the changes of scale, the single-sheet argument, distance
convergence, normal and projection bounds in a tube, and the
passage from Gaussian drop to the shrinker equation.
The compactness of the graphs and geometric passage to the limit are
part of the written argument.
-/

open Filter
open scoped RealInnerProductSpace Topology

namespace RicciFlow.MeanCurvature

/-- Scale the squared Type I estimate by multiplying time gaps
by the square of the length magnification. -/
-- BEGIN READER zoom_type
theorem zoom_type (Q t C K : ℝ) (hk : 0 < K) (h : Q ^ 2 * t ≤ C ^ 2) :
    (Q / K) ^ 2 * (K ^ 2 * t) ≤ C ^ 2 := by
  rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hk.ne')]
  exact h
-- END READER zoom_type

/-- Bound the remaining displacement by the integral of the Type I speed
bound. The square roots of the time gaps are v and w. -/
-- BEGIN READER zoom_travel
theorem zoom_travel (A v w d : ℝ) (ha : 0 ≤ A) (hw : 0 ≤ w)
    (h : d ≤ 2 * A * (v - w)) : d ≤ 2 * A * v := by
  linarith [mul_nonneg ha hw]
-- END READER zoom_travel

/-- The terminal label stays a bounded rescaled distance from the pole. -/
-- BEGIN READER zoom_center
theorem zoom_center (K A v d : ℝ) (hk : 0 < K) (h : d ≤ 2 * A * v) :
    K * d ≤ 2 * A * (K * v) := by
  linarith [mul_le_mul_of_nonneg_left h hk.le]
-- END READER zoom_center

/-- Both tangent-ball inequalities, expressed without reciprocal radii. -/
-- BEGIN READER zoom_pair
theorem zoom_pair (a h q z : ℝ)
    (hi : 2 * a * z ≤ h * q) (he : 2 * a * (-z) ≤ h * q) :
    2 * a * |z| ≤ h * q := by
  rcases le_total 0 z with hp | hn
  · rw [abs_of_nonneg hp]
    exact hi
  · rw [abs_of_nonpos hn]
    exact he
-- END READER zoom_pair

/-- A lower radius suffices throughout any slab with a uniform H bound. -/
-- BEGIN READER zoom_radius
theorem zoom_radius (a h r z d : ℝ) (ha : 0 < a) (hr : 0 ≤ r)
    (hh : r * h ≤ a) (h : 2 * a * |z| ≤ h * d ^ 2) :
    2 * r * |z| ≤ d ^ 2 := by
  apply le_of_mul_le_mul_left _ ha
  linarith [mul_le_mul_of_nonneg_left h hr, mul_le_mul_of_nonneg_right hh (sq_nonneg d)]
-- END READER zoom_radius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a direction having a definite normal component a nonzero chord
must be long. No estimate on the normal at the other endpoint is used. -/
-- BEGIN READER zoom_vertical
theorem zoom_vertical (w n : E) (r t : ℝ) (hr : 0 < r)
    (hw : ‖w‖ = 1) (hn : 1 / 2 ≤ |⟪w, n⟫|)
    (h : 2 * r * |⟪t • w, n⟫| ≤ ‖t • w‖ ^ 2) :
    t = 0 ∨ r ≤ |t| := by
  by_cases ht : t = 0
  · exact Or.inl ht
  right
  rw [real_inner_smul_left, abs_mul, norm_smul, hw, mul_one, Real.norm_eq_abs] at h
  apply le_of_mul_le_mul_left _ (abs_pos.mpr ht)
  linarith [mul_le_mul_of_nonneg_left hn (mul_nonneg hr.le (abs_nonneg t))]
-- END READER zoom_vertical

/-- A nearby second point on the same vertical line coincides with the first. -/
-- BEGIN READER zoom_unique
theorem zoom_unique (w n : E) (r t : ℝ) (hr : 0 < r)
    (hw : ‖w‖ = 1) (hn : 1 / 2 ≤ |⟪w, n⟫|)
    (h : 2 * r * |⟪t • w, n⟫| ≤ ‖t • w‖ ^ 2)
    (hs : ‖t • w‖ < r) : t • w = (0 : E) := by
  rw [norm_smul, hw, mul_one, Real.norm_eq_abs] at hs
  rw [(zoom_vertical w n r t hr hw hn h).resolve_right (not_le.mpr hs), zero_smul]
-- END READER zoom_unique

/-- Staying within the comparison radius along a normal makes
the base point strictly closer than any different label. -/
-- BEGIN READER zoom_nearest
theorem zoom_nearest (q n : E) (r t : ℝ) (hq : q ≠ 0) (hn : ‖n‖ = 1)
    (hs : |t| < r) (h : 2 * r * |⟪q, n⟫| ≤ ‖q‖ ^ 2) :
    t ^ 2 < ‖q - t • n‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hn, mul_one, Real.norm_eq_abs,
    sq_abs]
  have hp : 0 < r := (abs_nonneg t).trans_lt hs
  have hc : t * ⟪q, n⟫ ≤ |t| * |⟪q, n⟫| := by
    rw [← abs_mul]
    exact le_abs_self _
  have hq' := pow_pos (norm_pos_iff.mpr hq) 2
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith [mul_le_mul_of_nonneg_left hc hp.le,
    mul_le_mul_of_nonneg_left h (abs_nonneg t),
    mul_lt_mul_of_pos_right hs hq']
-- END READER zoom_nearest

/-- Oppositely placed open balls of a common radius are disjoint.
Adding the two squared center inequalities gives a bound on the variation
of the two unit normals in terms of the straight chord. -/
-- BEGIN READER zoom_normal_chord
theorem zoom_normal_chord (x y u v : E) (r : ℝ) (hr : 0 < r)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h₁ : Disjoint (Metric.ball (y + r • v) r) (Metric.ball (x - r • u) r))
    (h₂ : Disjoint (Metric.ball (y - r • v) r) (Metric.ball (x + r • u) r)) :
    r * ‖v - u‖ ≤ ‖y - x‖ := by
  have hp := (disjoint_ball_ball_iff hr hr).mp h₁
  have hm := (disjoint_ball_ball_iff hr hr).mp h₂
  rw [dist_eq_norm, show y + r • v - (x - r • u) =
    y - x + r • (v + u) by rw [smul_add]; abel] at hp
  rw [dist_eq_norm, show y - r • v - (x + r • u) =
    y - x - r • (v + u) by rw [smul_add]; abel] at hm
  have h := add_le_add (pow_le_pow_left₀ (add_pos hr hr).le hp 2)
    (pow_le_pow_left₀ (add_pos hr hr).le hm 2)
  rw [norm_add_sq_real, norm_sub_sq_real (y - x) _, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    mul_pow, norm_add_sq_real v u, hu, hv] at h
  apply (sq_le_sq₀ (mul_nonneg hr.le (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, norm_sub_sq_real, hu, hv]
  linarith
-- END READER zoom_normal_chord

/-- Quantitative continuity of the foot point. The displacement between
two base points is q. The two chord bounds control the loss from moving
those base points by signed amounts s and t in the directions u and v. -/
-- BEGIN READER zoom_tube_projection
theorem zoom_tube_projection (q u v : E) (r a s t : ℝ)
    (ha : a < r) (hs : |s| ≤ a) (ht : |t| ≤ a)
    (hu : 2 * r * |⟪q, u⟫| ≤ ‖q‖ ^ 2)
    (hv : 2 * r * |⟪q, v⟫| ≤ ‖q‖ ^ 2) :
    (r - a) * ‖q‖ ≤ r * ‖q + t • v - s • u‖ := by
  have ha₀ := (abs_nonneg s).trans hs
  have hr := ha₀.trans ha.le
  by_cases hq : q = 0
  · rw [hq, norm_zero, mul_zero]
    exact mul_nonneg hr (norm_nonneg _)
  have bound (w : E) (b : ℝ) (hb : |b| ≤ a)
      (hw : 2 * r * |⟪q, w⟫| ≤ ‖q‖ ^ 2) :
      2 * r * |b * ⟪q, w⟫| ≤ a * ‖q‖ ^ 2 := by
    rw [abs_mul, mul_left_comm]
    exact mul_le_mul hb hw (mul_nonneg (by linarith) (abs_nonneg _)) ha₀
  have h₁ := (mul_le_mul_of_nonneg_left (le_abs_self (s * ⟪q, u⟫))
    (show 0 ≤ 2 * r by linarith)).trans (bound u s hs hu)
  have h₂ := (mul_le_mul_of_nonneg_left (neg_le_abs (t * ⟪q, v⟫))
    (show 0 ≤ 2 * r by linarith)).trans (bound v t ht hv)
  have h := real_inner_le_norm q (q + t • v - s • u)
  rw [inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_smul_right, real_inner_smul_right] at h
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hq)
  linarith [mul_le_mul_of_nonneg_left h hr]
-- END READER zoom_tube_projection

/-- Crossing the boundary does not double the time Lipschitz constant
for signed distance. Here u is a time when the distance is zero. -/
-- BEGIN READER zoom_crossing
theorem zoom_crossing (x y a b u C : ℝ) (ha : x ≤ 0) (hb : 0 ≤ y)
    (hx : |x| ≤ C * (u - a)) (hy : |y| ≤ C * (b - u)) :
    |y - x| ≤ C * (b - a) := by
  rw [abs_of_nonneg (by linarith : 0 ≤ y - x)]
  rw [abs_of_nonpos ha] at hx
  rw [abs_of_nonneg hb] at hy
  linarith
-- END READER zoom_crossing

/-- Signed distances have absolute value equal to boundary distance.
A zero of the limit is approximated on exactly the specified slice. -/
-- BEGIN READER zoom_zero
theorem zoom_zero (u d : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0))
    (hd : ∀ j, d j = |u j|) : Tendsto d atTop (𝓝 0) := by
  have h : d = fun j ↦ |u j| := funext hd
  rw [h]
  simpa using hu.abs
-- END READER zoom_zero

/-- A vanishing weight at one point puts every chord there
in the tangent plane, including chords to other components. -/
-- BEGIN READER zoom_plane
theorem zoom_plane (q n : E) (a : ℝ) (ha : 0 < a)
    (h : 2 * a * |⟪q, n⟫| ≤ 0 * ‖q‖ ^ 2) : ⟪q, n⟫ = 0 := by
  rw [zero_mul] at h
  by_contra hn
  exact (not_lt.mpr h) (mul_pos (by positivity) (abs_pos.mpr hn))
-- END READER zoom_plane

/-- Scaling the positive weight used on a star-shaped boundary. -/
-- BEGIN READER zoom_support
theorem zoom_support (S t H K : ℝ) :
    (S + 2 * t * H) / K = S / K + 2 * t * (H / K) := by
  rw [add_div, mul_div_assoc]
-- END READER zoom_support

/-- The support term disappears and the coefficient of rescaled mean
curvature approaches twice the singular time. -/
-- BEGIN READER zoom_weight
theorem zoom_weight (S t H : ℕ → ℝ) (T h : ℝ)
    (hs : Tendsto S atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 T))
    (hh : Tendsto H atTop (𝓝 h)) :
    Tendsto (fun j ↦ S j + 2 * t j * H j) atTop (𝓝 (2 * T * h)) := by
  simpa using hs.add (((tendsto_const_nhds (x := (2 : ℝ))).mul ht).mul hh)
-- END READER zoom_weight

/-- Away from a ball, one half of the Gaussian exponent gives
a uniform small factor. The other half has twice the variance. -/
-- BEGIN READER zoom_tail
theorem zoom_tail (A b x R : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ b) (hx : R ≤ x) :
    A * Real.exp (-(2 * b * x)) ≤
      Real.exp (-(b * R)) * (A * Real.exp (-(b * x))) := by
  rw [← mul_assoc, mul_comm _ A, mul_assoc A, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    linarith [mul_le_mul_of_nonneg_left hx hb])) ha
-- END READER zoom_tail

/-- Pass from compactly supported tests to Gaussian area.
Use the same cutoff on the sequence and on its limit. -/
-- BEGIN READER zoom_cutoff
theorem zoom_cutoff (A B a b e : ℝ) (ha : 0 ≤ A - a) (ha' : A - a ≤ e)
    (hb : 0 ≤ B - b) (hb' : B - b ≤ e) (hc : |a - b| ≤ e) :
    |A - B| ≤ 2 * e := by
  rw [abs_le] at hc ⊢
  constructor <;> linarith
-- END READER zoom_cutoff

/-- If both endpoint areas tend to the same number, a defect paid
for by their difference tends to zero. -/
-- BEGIN READER zoom_drop
theorem zoom_drop (a b d : ℕ → ℝ) (L : ℝ)
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 L))
    (hd : ∀ j, 0 ≤ d j) (hd' : ∀ j, d j ≤ a j - b j) :
    Tendsto d atTop (𝓝 0) := by
  have h := ha.sub hb
  rw [sub_self] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h hd hd'
-- END READER zoom_drop

end RicciFlow.MeanCurvature
