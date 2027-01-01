/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A strict comparison for the curvature term on a steady three-manifold

The sectional curvatures and the components of a symmetric tensor are
real inputs in an orthonormal Ricci frame. The scalar comparison for
the heat equation is separate. We check the algebra used there and
the last step with the decreasing comparison function.
-/

open Filter
open scoped Topology

namespace RicciFlow.Geometry.WingPinching

-- BEGIN READER nearby
theorem nearby {A D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h : (D + 1) * A - E * (D + 1) ^ 2 / 2 ≤ D * (A + E * (2 * D + 1))) :
    A ≤ 3 * (D + 1) ^ 2 * E := by
  linarith [mul_nonneg hE hD, mul_nonneg hE (sq_nonneg D)]
-- END READER nearby

-- BEGIN READER power
theorem power {R d u S G : ℝ} (hR : 0 < R) (hd : 0 < d) (hd' : d ≤ 1)
    (hu : 0 ≤ u) (hS : R ^ 2 ≤ 3 * S) (hG : 0 ≤ G) :
    2 * d / 3 * (u * R) ≤ 2 * d * u / R * S + d * (1 - d) * u / R ^ 2 * G := by
  have he : 0 ≤ d * (1 - d) * u / R ^ 2 * G := by
    have : 0 ≤ 1 - d := by linarith
    positivity
  refine le_add_of_le_of_nonneg ?_ he
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hR, div_mul_eq_mul_div,
    div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
  linarith [mul_le_mul_of_nonneg_left hS (mul_nonneg hd.le hu)]
-- END READER power

-- BEGIN READER quotient
theorem quotient {a b c s p q : ℝ} (hs : s = a + b + c) (hp : p = a * b + b * c + c * a)
    (hq : 2 * s * q = (a + b) ^ 2 + (b + c) ^ 2 + (c + a) ^ 2) :
    q * s = s ^ 2 - p ∧ q ^ 2 * s ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2) * s ^ 2 + p ^ 2 := by
  have h : q * s = s ^ 2 - p := by
    rw [hs] at hq
    rw [hs, hp]
    linarith
  refine ⟨h, ?_⟩
  rw [← mul_pow, h, hs, hp]
  ring
-- END READER quotient

-- BEGIN READER gap
theorem gap {a b c s p q : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : s = a + b + c) (hp : p = a * b + b * c + c * a)
    (hq : q * s = s ^ 2 - p) :
    0 < q ∧ 0 ≤ 3 * q - 2 * s ∧
      (3 * q - 2 * s = 0 → a = b ∧ b = c) := by
  have hpos : 0 < s := by linarith
  have h : 2 * (3 * q - 2 * s) * s =
      (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by
    rw [hs, hp] at hq
    rw [hs]
    linarith
  have hn : 0 ≤ 3 * q - 2 * s := by
    apply nonneg_of_mul_nonneg_left _ hpos
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  refine ⟨by linarith, hn, ?_⟩
  intro z
  rw [z] at h
  have h1 : (a - b) ^ 2 = 0 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have h2 : (b - c) ^ 2 = 0 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1), sub_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
-- END READER gap

-- BEGIN READER determinant
theorem determinant {a b c s p q : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : s = a + b + c) (hp : p = a * b + b * c + c * a)
    (hq : 2 * s * q = (a + b) ^ 2 + (b + c) ^ 2 + (c + a) ^ 2) :
    0 < q ∧ 0 < q ^ 2 - c ^ 2 ∧
    0 ≤ q * (q ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)) - 2 * a * b * c ∧
    (q * (q ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)) - 2 * a * b * c = 0 → a = b ∧ b = c) := by
  obtain ⟨h1,h2⟩ := quotient hs hp hq
  obtain ⟨h3,h4,h5⟩ := gap ha hb hc hs hp h1
  have hpos : 0 < s := by linarith
  have hm : 0 < q ^ 2 - c ^ 2 := by
    apply pos_of_mul_pos_left _ (sq_nonneg s)
    linarith [mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hpos),
      mul_nonneg (sq_nonneg b) (sq_nonneg s), sq_nonneg p]
  have h6 : 0 ≤ p ^ 2 - 3 * a * b * c * s := by
    rw [hp, hs]
    linarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
  have hu : (q * (q ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)) - 2 * a * b * c) * s ^ 2 =
      q * (p ^ 2 - 3 * a * b * c * s) + a * b * c * s * (3 * q - 2 * s) := by
    linarith [congrArg (fun t => q * t) h2]
  have h7 := mul_nonneg h3.le h6
  have h8 : 0 < a * b * c * s := by positivity
  refine ⟨h3, hm, ?_, ?_⟩
  · apply nonneg_of_mul_nonneg_left _ (sq_pos_of_pos hpos)
    rw [hu]
    exact add_nonneg h7 (mul_nonneg h8.le h4)
  · intro h
    rw [h] at hu
    apply h5
    have he : a * b * c * s * (3 * q - 2 * s) ≤ a * b * c * s * 0 := by linarith
    exact le_antisymm (le_of_mul_le_mul_left he h8) h4
-- END READER determinant

-- BEGIN READER squares
theorem squares (a b c q x y z : ℝ) :
    q * (q ^ 2 - c ^ 2) *
        (q * (x ^ 2 + y ^ 2 + z ^ 2) - 2 * (c * x * y + b * x * z + a * y * z)) =
      (q ^ 2 - c ^ 2) * (q * x - c * y - b * z) ^ 2 +
      ((q ^ 2 - c ^ 2) * y - (q * a + b * c) * z) ^ 2 +
      q * (q * (q ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)) - 2 * a * b * c) * z ^ 2 := by
  ring
-- END READER squares

-- BEGIN READER diagonal
theorem diagonal {a b c q : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hq : 2 * (a + b + c) * q = (a + b) ^ 2 + (b + c) ^ 2 + (c + a) ^ 2)
    (x y z : ℝ) :
    2 * (c * x * y + b * x * z + a * y * z) ≤ q * (x ^ 2 + y ^ 2 + z ^ 2) ∧
    (2 * (c * x * y + b * x * z + a * y * z) = q * (x ^ 2 + y ^ 2 + z ^ 2) →
      (a = b ∧ b = c) ∨ (x = 0 ∧ y = 0 ∧ z = 0)) := by
  obtain ⟨h1,h2,h3,h4⟩ := determinant ha hb hc rfl rfl hq
  have h := squares a b c q x y z
  have hu := mul_nonneg h2.le (sq_nonneg (q * x - c * y - b * z))
  have hv := sq_nonneg ((q ^ 2 - c ^ 2) * y - (q * a + b * c) * z)
  have hw := mul_nonneg (mul_nonneg h1.le h3) (sq_nonneg z)
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (mul_pos h1 h2)
    rw [mul_comm, h]
    exact add_nonneg (add_nonneg hu hv) hw
  intro he
  by_cases heq : q * (q ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)) - 2 * a * b * c = 0
  · exact Or.inl (h4 heq)
  right
  rw [he, sub_self, mul_zero] at h
  have hz : z = 0 := by
    by_contra hn
    have hh := mul_pos (mul_pos h1 (lt_of_le_of_ne h3 (Ne.symm heq))) (sq_pos_of_ne_zero hn)
    linarith
  rw [hz, mul_zero, sub_zero, mul_zero, sub_zero] at h
  have hy : y = 0 := by
    by_contra hn
    have hh := sq_pos_of_ne_zero (mul_ne_zero h2.ne' hn)
    have hi := mul_nonneg h2.le (sq_nonneg (q * x - c * y))
    linarith
  rw [hy] at h
  have hx : x = 0 := by
    by_contra hn
    have hh := mul_pos h2 (sq_pos_of_ne_zero (mul_ne_zero h1.ne' hn))
    linarith
  exact ⟨hx, hy, hz⟩
-- END READER diagonal


-- BEGIN READER tensor
theorem tensor {a b c q : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hq : 2 * (a + b + c) * q = (a + b) ^ 2 + (b + c) ^ 2 + (c + a) ^ 2)
    (x y z u v w : ℝ) :
    2 * (c * x * y + b * x * z + a * y * z - a * u ^ 2 - b * v ^ 2 - c * w ^ 2) ≤
      q * (x ^ 2 + y ^ 2 + z ^ 2 + 2 * (u ^ 2 + v ^ 2 + w ^ 2)) ∧
    (2 * (c * x * y + b * x * z + a * y * z - a * u ^ 2 - b * v ^ 2 - c * w ^ 2) =
      q * (x ^ 2 + y ^ 2 + z ^ 2 + 2 * (u ^ 2 + v ^ 2 + w ^ 2)) →
       (a = b ∧ b = c) ∨ (x = 0 ∧ y = 0 ∧ z = 0 ∧ u = 0 ∧ v = 0 ∧ w = 0)) := by
  obtain ⟨h, he⟩ := diagonal ha hb hc hq x y z
  have hp := (determinant ha hb hc rfl rfl hq).1
  have h1 := mul_nonneg ha.le (sq_nonneg u)
  have h2 := mul_nonneg hb.le (sq_nonneg v)
  have h3 := mul_nonneg hc.le (sq_nonneg w)
  have h4 := mul_nonneg hp.le (sq_nonneg u)
  have h5 := mul_nonneg hp.le (sq_nonneg v)
  have h6 := mul_nonneg hp.le (sq_nonneg w)
  constructor
  · linarith
  intro hh
  have hh' : u ^ 2 + v ^ 2 + w ^ 2 = 0 := by
    apply (mul_eq_zero.mp (show q * (u ^ 2 + v ^ 2 + w ^ 2) = 0 by linarith)).resolve_left
    exact hp.ne'
  have hu : u = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w])
  have hv : v = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w])
  have hw : w = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w])
  rcases he (by linarith) with e | ⟨ex, ey, ez⟩
  · exact Or.inl e
  · exact Or.inr ⟨ex, ey, ez, hu, hv, hw⟩
-- END READER tensor

-- BEGIN READER heat
theorem heat {u h : ℕ → ℝ} (hu : Antitone u) (hb : ∀ n, 0 ≤ u n)
    (hh : ∀ n, 0 ≤ h n)
    (hcomp : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n, h n ≤ ε + C * (u n - u (n + 1))) :
    Tendsto h atTop (𝓝 0) := by
  have hl := tendsto_atTop_ciInf hu (show BddBelow (Set.range u) from
    ⟨0, by rintro _ ⟨n, rfl⟩; exact hb n⟩)
  have hl' := (tendsto_add_atTop_iff_nat 1).2 hl
  have hd : Tendsto (fun n => u n - u (n + 1)) atTop (𝓝 0) := by
    simpa only [sub_self] using hl.sub hl'
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp := half_pos hε
  obtain ⟨C, hC⟩ := hcomp _ hp
  have ht : Tendsto (fun n => C * (u n - u (n + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hd
  filter_upwards [ht.eventually (gt_mem_nhds hp)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hh n)]
  linarith [hC n]
-- END READER heat

-- BEGIN READER flat
theorem flat {E : Type*} {A : E → ℝ} {D : E → E → ℝ} {K : E}
    (hA : A K = 1) (hD : ∀ Y, D K Y = 0)
    (hw : ∀ X Y Z, A X * D Y Z - A Y * D X Z + A Z * D X Y = 0) :
    ∀ Y Z, D Y Z = 0 := by
  intro Y Z
  simpa [hA, hD] using hw K Y Z
-- END READER flat

end RicciFlow.Geometry.WingPinching
