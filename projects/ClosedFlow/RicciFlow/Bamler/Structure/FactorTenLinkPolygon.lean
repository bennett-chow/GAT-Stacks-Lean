/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-! # Cyclic equal-angle polygons cannot have zero sum

Euclidean input for Bamler III (arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, §17.1,
near line 7332), as recorded in the project notes,
"Testing a link circle with finitely many chords".

If `e : ℕ → V` is `2m`-periodic, all `e j` have norm `d > 0`, consecutive vectors make the
angle `h > 0` with `m * h < π`, then `∑_{j < 2m} e j ≠ 0`. Indeed, by the angle triangle
inequality `∠(e 0, e j) ≤ j h` and `∠(e (m + j), e 0) ≤ (m - j) h`, so pairing `j` with
`m + j` gives `⟪e 0, ∑ e j⟫ > 0`. A chord-length version is also given.
-/

namespace RicciFlow.Bamler.Structure

open InnerProductGeometry

/-- Angles along a chain with consecutive angle `h` grow at most linearly. -/
theorem angle_chain_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {h : ℝ} (e : ℕ → V) (hne : ∀ j, e j ≠ 0) (hstep : ∀ j, angle (e j) (e (j + 1)) ≤ h)
    (a k : ℕ) : angle (e a) (e (a + k)) ≤ k * h := by
  induction k with
  | zero => simp [angle_self (hne a)]
  | succ k ih =>
    calc angle (e a) (e (a + (k + 1)))
        ≤ angle (e a) (e (a + k)) + angle (e (a + k)) (e (a + k + 1)) :=
          angle_le_angle_add_angle _ _ _
      _ ≤ k * h + h := add_le_add ih (hstep _)
      _ = ((k + 1 : ℕ) : ℝ) * h := by push_cast; ring

theorem false_of_cyclic_equal_angle_polygon {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (m : ℕ) (hm : 0 < m) {h d : ℝ} (hh : 0 < h)
    (hmh : (m : ℝ) * h < Real.pi) (hd : 0 < d) (e : ℕ → V)
    (hper : ∀ j, e (j + 2 * m) = e j) (hnorm : ∀ j, ‖e j‖ = d)
    (hinner : ∀ j, inner ℝ (e j) (e (j + 1)) = d ^ 2 * Real.cos h)
    (hsum : ∑ j ∈ Finset.range (2 * m), e j = 0) : False := by
  have hne : ∀ j, e j ≠ 0 := fun j H => by
    have := hnorm j
    rw [H, norm_zero] at this
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hhpi : h ≤ Real.pi := by nlinarith
  have hstep : ∀ j, angle (e j) (e (j + 1)) ≤ h := by
    intro j
    have hcos : Real.cos (angle (e j) (e (j + 1))) = Real.cos h := by
      rw [cos_angle, hinner, hnorm, hnorm]
      field_simp
    have := Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨hh.le, hhpi⟩ hcos
    exact this.le
  have hinner_ge : ∀ a b : ℕ, ∀ c : ℝ, angle (e a) (e b) ≤ c → c ≤ Real.pi →
      d ^ 2 * Real.cos c ≤ inner ℝ (e a) (e b) := by
    intro a b c hab hc
    rw [← cos_angle_mul_norm_mul_norm, hnorm, hnorm]
    have := Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) hc hab
    nlinarith [sq_nonneg d]
  have hpair : ∀ j ∈ Finset.range m,
      0 < inner ℝ (e 0) (e j) + inner ℝ (e 0) (e (m + j)) := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hjmR : (j : ℝ) < m := by exact_mod_cast hjm
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 : angle (e 0) (e j) ≤ j * h := by
      simpa using angle_chain_le e hne hstep 0 j
    have h2 : angle (e (m + j)) (e 0) ≤ ((m - j : ℕ) : ℝ) * h := by
      have := angle_chain_le e hne hstep (m + j) (m - j)
      have heq : m + j + (m - j) = 0 + 2 * m := by omega
      rwa [heq, hper] at this
    rw [Nat.cast_sub hjm.le] at h2
    have hjh : (j : ℝ) * h ≤ Real.pi := by nlinarith
    have hmjh : ((m : ℝ) - j) * h ≤ Real.pi := by nlinarith
    have i1 := hinner_ge 0 j _ h1 hjh
    have i2 := hinner_ge (m + j) 0 _ h2 hmjh
    rw [real_inner_comm] at i2
    have hcpos : 0 < Real.cos ((j : ℝ) * h) + Real.cos (((m : ℝ) - j) * h) := by
      have hlt : ((m : ℝ) - j) * h < Real.pi - j * h := by nlinarith
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith) hlt
      rw [Real.cos_pi_sub] at this
      linarith
    have hd2 : 0 < d ^ 2 := by positivity
    nlinarith
  have hpos : 0 < inner ℝ (e 0) (∑ j ∈ Finset.range (2 * m), e j) := by
    rw [two_mul, Finset.sum_range_add, inner_add_right, inner_sum, inner_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_pos hpair (Finset.nonempty_range_iff.mpr hm.ne')
  rw [hsum, inner_zero_right] at hpos
  exact lt_irrefl _ hpos

theorem false_of_cyclic_equal_chord_polygon {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (m : ℕ) (hm : 0 < m) {h d : ℝ} (hh : 0 < h)
    (hmh : (m : ℝ) * h < Real.pi) (hd : 0 < d) (e : ℕ → V)
    (hper : ∀ j, e (j + 2 * m) = e j) (hnorm : ∀ j, ‖e j‖ = d)
    (hchord : ∀ j, ‖e j + e (j + 1)‖ = 2 * d * Real.cos (h / 2))
    (hsum : ∑ j ∈ Finset.range (2 * m), e j = 0) : False := by
  refine false_of_cyclic_equal_angle_polygon m hm hh hmh hd e hper hnorm ?_ hsum
  intro j
  have h1 := norm_add_sq_real (e j) (e (j + 1))
  rw [hchord, hnorm, hnorm] at h1
  have h2 := Real.cos_sq (h / 2)
  rw [show 2 * (h / 2) = h by ring] at h2
  have h3 : (2 * d * Real.cos (h / 2)) ^ 2 = 4 * d ^ 2 * Real.cos (h / 2) ^ 2 := by ring
  rw [h3, h2] at h1
  linarith

end RicciFlow.Bamler.Structure
