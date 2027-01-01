/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-sided interpolation for the Fisher deficit

F 0 is a scalar primitive of the localized average along a backwards
heat law. This file proves only the interpolation step. Its hypotheses
on the derivatives and size of F are the inputs from the geometry.
-/

open Set

namespace RicciFlow.Bamler

/-- Read the size of a secant slope at some interior time. -/
-- BEGIN READER abs_deriv_mul_length
theorem abs_deriv_mul_length {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (g x) x) :
    ∃ t ∈ Ioo a b, (b - a) * |g t| = |f b - f a| := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g hab
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  refine ⟨t, ht, ?_⟩
  have hs := sub_pos.mpr hab
  rw [he, abs_div, abs_of_pos hs, mul_div_cancel₀ _ hs.ne']
-- END READER abs_deriv_mul_length

/-- Estimate the first derivative at the left endpoint. F j is the j-th
derivative. The proof takes a short difference of the whole family and
applies the estimate of order one less on a shorter interval. -/
-- BEGIN READER endpoint_derivative_bound
theorem endpoint_derivative_bound (m : ℕ) (F : ℕ → ℝ → ℝ) {h B M : ℝ}
    (hh : 0 < h) (hM : 0 ≤ M)
    (hd : ∀ j ≤ m, ∀ x ∈ Icc 0 ((m : ℝ) * h), HasDerivAt (F j) (F (j + 1) x) x)
    (hB : ∀ x ∈ Icc 0 ((m : ℝ) * h), |F 0 x| ≤ B)
    (htop : ∀ x ∈ Icc 0 ((m : ℝ) * h), |F (m + 1) x| ≤ M) :
    h * |F 1 0| ≤ (2 ^ (m + 1) - 2) * B + h ^ (m + 1) * M := by
  induction m generalizing F B M with
  | zero =>
    simpa using mul_le_mul_of_nonneg_left (htop 0 (by simp)) hh.le
  | succ m ih =>
    have hm : 0 ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
    have he : ((m + 1 : ℕ) : ℝ) * h = (m : ℝ) * h + h := by push_cast; ring
    have inc : Icc 0 h ⊆ Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * h) :=
      Icc_subset_Icc le_rfl (by rw [he]; exact le_add_of_nonneg_left hm)
    obtain ⟨s, hs, hsmall⟩ := abs_deriv_mul_length (f := F 0) (g := F 1) hh
      (fun x hx => hd 0 (Nat.zero_le _) x (inc hx))
    rw [sub_zero] at hsmall
    have hval : h * |F 1 s| ≤ 2 * B := by
      rw [hsmall, two_mul]
      exact (abs_sub _ _).trans (add_le_add (hB h (inc (right_mem_Icc.mpr hh.le)))
        (hB 0 (inc (left_mem_Icc.mpr hh.le))))
    let G (j : ℕ) (x : ℝ) := F j (x + s) - F j x
    have cover (x : ℝ) (hx : x ∈ Icc 0 ((m : ℝ) * h)) :
        Icc x (x + s) ⊆ Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * h) :=
      Icc_subset_Icc hx.1 (by rw [he]; exact add_le_add hx.2 hs.2.le)
    have hxs (x : ℝ) : x < x + s := lt_add_of_pos_right x hs.1
    have dG : ∀ j ≤ m, ∀ x ∈ Icc 0 ((m : ℝ) * h),
        HasDerivAt (G j) (G (j + 1) x) x := by
      intro j hj x hx
      have d := hd j (Nat.le.step hj)
      have dr := d (x + s) (cover x hx (right_mem_Icc.mpr (hxs x).le))
      have dl := d x (cover x hx (left_mem_Icc.mpr (hxs x).le))
      simpa [G, Function.comp_def, Pi.sub_def] using!
        (dr.comp x ((hasDerivAt_id' x).add_const s)).sub dl
    have bG : ∀ x ∈ Icc 0 ((m : ℝ) * h), |G 0 x| ≤ 2 * B := by
      intro x hx
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add
        (hB _ (cover x hx (right_mem_Icc.mpr (hxs x).le)))
        (hB _ (cover x hx (left_mem_Icc.mpr (hxs x).le))))
    have tG : ∀ x ∈ Icc 0 ((m : ℝ) * h), |G (m + 1) x| ≤ h * M := by
      intro x hx
      obtain ⟨t, ht, ht'⟩ := abs_deriv_mul_length (f := F (m + 1)) (g := F (m + 1 + 1))
        (hxs x) (fun y hy => hd (m + 1) le_rfl y (cover x hx hy))
      rw [add_sub_cancel_left] at ht'
      change |F (m + 1) (x + s) - F (m + 1) x| ≤ _
      rw [← ht']
      exact mul_le_mul hs.2.le (htop t (cover x hx (Ioo_subset_Icc_self ht)))
        (abs_nonneg _) hh.le
    have hdiff := ih G (mul_nonneg hh.le hM) dG bG tG
    simp only [G, zero_add] at hdiff
    have htri : |F 1 0| ≤ |F 1 s| + |F 1 s - F 1 0| := by
      simpa using abs_sub (F 1 s) (F 1 s - F 1 0)
    calc
      _ ≤ h * (|F 1 s| + |F 1 s - F 1 0|) := mul_le_mul_of_nonneg_left htri hh.le
      _ ≤ 2 * B + ((2 ^ (m + 1) - 2) * (2 * B) + h ^ (m + 1) * (h * M)) := by
        rw [mul_add]
        exact add_le_add hval hdiff
      _ = _ := by rw [pow_succ (2 : ℝ) (m + 1), pow_succ h (m + 1)]; ring
-- END READER endpoint_derivative_bound

/-- Put the two error terms on the same scale. In the geometric application
the entropy deficit is at most h ^ (m + 1). -/
-- BEGIN READER endpoint_derivative_balanced
theorem endpoint_derivative_balanced (m : ℕ) (F : ℕ → ℝ → ℝ) {h M : ℝ}
    (hh : 0 < h) (hM : 0 ≤ M)
    (hd : ∀ j ≤ m, ∀ x ∈ Icc 0 ((m : ℝ) * h), HasDerivAt (F j) (F (j + 1) x) x)
    (hB : ∀ x ∈ Icc 0 ((m : ℝ) * h), |F 0 x| ≤ 2 * h ^ (m + 1))
    (htop : ∀ x ∈ Icc 0 ((m : ℝ) * h), |F (m + 1) x| ≤ M) :
    |F 1 0| ≤ (2 * (2 ^ (m + 1) - 2) + M) * h ^ m := by
  apply le_of_mul_le_mul_left _ hh
  calc
    _ ≤ _ := endpoint_derivative_bound m F hh hM hd hB htop
    _ = _ := by rw [pow_succ h]; ring
-- END READER endpoint_derivative_balanced

end RicciFlow.Bamler
