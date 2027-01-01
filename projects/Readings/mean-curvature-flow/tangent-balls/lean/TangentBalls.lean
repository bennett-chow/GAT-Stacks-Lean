/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tangent balls under mean curvature flow

The geometric input is the written computation with the paired directions.
Here we check the distance test, reflection, contact inequalities, a first
time on a compact bad set and limiting and model calculations.
-/

open Filter
open scoped RealInnerProductSpace

namespace RicciFlow.MeanCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The open ball with center x - r n avoids y precisely on this side
of the two-point inequality, with q = x - y. -/
-- BEGIN READER rolling_distance
theorem rolling_distance (q n : E) (r : ℝ) (hn : ‖n‖ = 1) :
    r ^ 2 ≤ ‖q - r • n‖ ^ 2 ↔ 0 ≤ ‖q‖ ^ 2 - 2 * r * ⟪q, n⟫ := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hn, mul_one, Real.norm_eq_abs,
    sq_abs]
  constructor <;> intro h <;> linarith
-- END READER rolling_distance

/-- Substitute the radius α/F and clear the positive factor F. -/
-- BEGIN READER rolling_radius
theorem rolling_radius (α F d k : ℝ) (hf : 0 < F) :
    0 ≤ d ^ 2 - 2 * (α / F) * k ↔ 2 * α * k ≤ F * d ^ 2 := by
  rw [sub_nonneg, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hf, mul_comm _ F]
-- END READER rolling_radius

/-- Reflection in the hyperplane perpendicular to a unit chord preserves
inner products. -/
-- BEGIN READER rolling_mirror
theorem rolling_mirror (w u v : E) (hw : ‖w‖ = 1) :
    ⟪u - (2 * ⟪u, w⟫) • w, v - (2 * ⟪v, w⟫) • w⟫ = ⟪u, v⟫ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hw, real_inner_comm w v]
  ring
-- END READER rolling_mirror

/-- At a zero, the reflected normal is exactly the vector from
differentiating in the second point. The coefficient a can be negative. -/
-- BEGIN READER rolling_normal
theorem rolling_normal (w n : E) (d a : ℝ) (hd : 0 < d)
    (hz : a * d ^ 2 / 2 - ⟪d • w, n⟫ = 0) :
    n - (2 * ⟪n, w⟫) • w = n - a • (d • w) := by
  rw [real_inner_smul_left, real_inner_comm n w] at hz
  have h : 2 * ⟪n, w⟫ = a * d := by
    apply mul_left_cancel₀ hd.ne'
    linarith
  rw [h, mul_smul]
-- END READER rolling_normal

/-- An original tangent is taken to a vector orthogonal to n - a q. -/
-- BEGIN READER rolling_tangent
theorem rolling_tangent (w n e : E) (d a : ℝ) (hd : 0 < d)
    (hw : ‖w‖ = 1) (he : ⟪e, n⟫ = 0)
    (hz : a * d ^ 2 / 2 - ⟪d • w, n⟫ = 0) :
    ⟪e - (2 * ⟪e, w⟫) • w, n - a • (d • w)⟫ = 0 := by
  rw [← rolling_normal w n d a hd hz, rolling_mirror w e n hw, he]
-- END READER rolling_tangent

/-- Three chord variations in the paired second derivative. -/
-- BEGIN READER rolling_chord
theorem rolling_chord (w e : E) (d b : ℝ) (hw : ‖w‖ = 1) :
    let c := ⟪e, w⟫
    let v := e - (e - (2 * c) • w)
    ‖v‖ ^ 2 = 4 * c ^ 2 ∧ ⟪d • w, v⟫ = 2 * d * c ∧
      ⟪v, b • e⟫ = 2 * b * c ^ 2 := by
  dsimp
  rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, hw, mul_one, sq_abs,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hw,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm w e]
  refine ⟨?_, ?_, ?_⟩ <;> ring
-- END READER rolling_chord

/-- Minimize time on the compact set of bad configurations. This does
not assert that pairs of distinct points form a compact space. -/
-- BEGIN READER rolling_first
theorem rolling_first {Y : Type*} [TopologicalSpace Y] (s : Set (ℝ × Y))
    (hs : IsCompact s) (hne : s.Nonempty) (hp : ∀ z ∈ s, 0 < z.1) :
    ∃ z ∈ s, 0 < z.1 ∧ ∀ w ∈ s, z.1 ≤ w.1 := by
  obtain ⟨z, hz, h⟩ := hs.exists_isMinOn hne continuous_fst.continuousOn
  exact ⟨z, hz, hp z hz, fun _ hw => h hw⟩
-- END READER rolling_first

/-- On a null vector, the reaction term and frame corrections are zero. -/
-- BEGIN READER rolling_diagonal
theorem rolling_diagonal (P ε F r t l : ℝ) (he : 0 < ε) (hf : 0 < F)
    (hr : r = 0) (ht : t ≤ 0) (hl : 0 ≤ l) (heq : t - l = P * r + ε * F) :
    False := by
  rw [hr, mul_zero] at heq
  linarith [mul_pos he hf]
-- END READER rolling_diagonal

/-- The x-gradient changes the sign of the whole contribution from
one principal direction. -/
-- BEGIN READER rolling_direction
theorem rolling_direction (a b d c u : ℝ) (hd : 0 < d)
    (hx : d ^ 2 * u / 2 + d * (a - b) * c = 0) :
    -a * (4 * c ^ 2) - 2 * u * (2 * d * c) + 2 * (2 * b * c ^ 2) =
      4 * (a - b) * c ^ 2 := by
  have h : d * u + 2 * (a - b) * c = 0 := by
    apply mul_left_cancel₀ hd.ne'
    linarith
  linarith [congrArg (fun z : ℝ ↦ z * c) h]
-- END READER rolling_direction

/-- Summing the paired trace cannot yield a first off-diagonal contact. -/
-- BEGIN READER rolling_contact
theorem rolling_contact {ι : Type*} (s : Finset ι) (b c u : ι → ℝ)
    (a d ε F P Z t l : ℝ) (hd : 0 < d) (he : 0 < ε) (hf : 0 < F)
    (hb : ∀ i ∈ s, b i ≤ a)
    (hx : ∀ i ∈ s, d ^ 2 * u i / 2 + d * (a - b i) * c i = 0)
    (hz : Z = 0) (ht : t ≤ 0) (hl : 0 ≤ l)
    (eq : t - l = P * Z + ε * F * d ^ 2 / 2 +
      ∑ i ∈ s, (-a * (4 * c i ^ 2) - 2 * u i * (2 * d * c i) + 2 * (2 * b i * c i ^ 2))) :
    False := by
  have h : 0 ≤ ∑ i ∈ s,
      (-a * (4 * c i ^ 2) - 2 * u i * (2 * d * c i) + 2 * (2 * b i * c i ^ 2)) := by
    apply Finset.sum_nonneg
    intro i hi
    rw [rolling_direction a (b i) d (c i) (u i) hd (hx i hi)]
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hb i hi))) (sq_nonneg _)
  rw [hz, mul_zero] at eq
  linarith [mul_pos (mul_pos he hf) (pow_pos hd 2)]
-- END READER rolling_contact

/-- Let the strict slope tend to zero from the right at a fixed pair. -/
-- BEGIN READER rolling_limit
theorem rolling_limit (k C F t : ℝ) (h : ∀ ε : ℝ, 0 < ε → k ≤ (C + ε * (1 + t)) * F) :
    k ≤ C * F := by
  have h0 : Continuous (fun ε : ℝ ↦ (C + ε * (1 + t)) * F) :=
    (continuous_const.add (continuous_id.mul continuous_const)).mul continuous_const
  have ht := h0.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
  simpa using ge_of_tendsto ht (eventually_mem_nhdsWithin.mono h)
-- END READER rolling_limit

/-- The trace cross term in the support function cancels the derivative
of the time coefficient. Here u and v are the two heat operators. -/
-- BEGIN READER rolling_support
theorem rolling_support (t P S H u v : ℝ)
    (hu : u = P * S - 2 * H) (hv : v = P * H) :
    u + 2 * H + 2 * t * v = P * (S + 2 * t * H) := by
  rw [hu, hv]
  ring
-- END READER rolling_support

/-- Comparison with the initial positive minimum, after weighting by
the exponential of minus a strict upper bound for P. -/
-- BEGIN READER rolling_floor
theorem rolling_floor (P C m v t l w : ℝ) (hc : P < C) (hp : 0 ≤ P)
    (hm : 0 < m) (hv : v < 0) (hw : 0 < w) (ht : t ≤ 0) (hl : 0 ≤ l)
    (eq : t - l = (P - C) * v + P * m * w) : False := by
  linarith [mul_pos_of_neg_of_neg (sub_neg.mpr hc) hv,
    mul_nonneg (mul_nonneg hp hm.le) hw.le]
-- END READER rolling_floor

/-- On two equal disjoint spheres the exterior constant increases
when their common radius decreases. -/
-- BEGIN READER rolling_spheres
theorem rolling_spheres (m D R r : ℝ) (hm : 0 < m) (hd : 0 < D)
    (hr : 0 < r) (hs : r < R) :
    m * (D - 2 * R) / (2 * R) < m * (D - 2 * r) / (2 * r) := by
  rw [div_lt_div_iff₀ (mul_pos (by norm_num) (hr.trans hs)) (mul_pos (by norm_num) hr)]
  linarith [mul_pos (mul_pos hm hd) (sub_pos.mpr hs)]
-- END READER rolling_spheres

/-- The meridian plus the rotational principal curvature has its
smallest value on the inner equator, here with minor radius one. -/
-- BEGIN READER rolling_torus
theorem rolling_torus (R c : ℝ) (hr : 2 < R) (hc : -1 ≤ c) :
    0 < (R - 2) / (R - 1) ∧ (R - 2) / (R - 1) ≤ 1 + c / (R + c) := by
  have h : 0 < R - 1 := by linarith
  have hp : 0 < R + c := by linarith
  refine ⟨div_pos (by linarith) h, ?_⟩
  conv_rhs => rw [← div_self hp.ne', ← add_div]
  rw [div_le_div_iff₀ h hp]
  linarith [mul_nonneg (show 0 ≤ R by linarith) (show 0 ≤ c + 1 by linarith)]
-- END READER rolling_torus

/-- At a point with c = -u < 0 the maximal exterior radius is R/u - 1.
Multiply by the mean curvature and compare to the inner equator. -/
-- BEGIN READER rolling_hole
theorem rolling_hole (R u : ℝ) (hr : 2 < R) (hu : 0 < u) (ht : u ≤ 1) :
    R - 2 ≤ (1 - u / (R - u)) * ((R - u) / u) := by
  have h : R - u ≠ 0 := by linarith
  rw [← mul_div_assoc, sub_mul, one_mul, div_mul_cancel₀ _ h, le_div_iff₀ hu]
  linarith [mul_nonneg (show 0 ≤ R by linarith) (sub_nonneg.mpr ht)]
-- END READER rolling_hole

end RicciFlow.MeanCurvature
