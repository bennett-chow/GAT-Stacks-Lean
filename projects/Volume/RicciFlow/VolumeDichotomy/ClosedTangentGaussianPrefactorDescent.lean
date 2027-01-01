/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing a finite initial prefactor by quantitative improvement -/
namespace RicciFlow.VolumeDichotomy

/-- An upward closed family of valid prefactors with a finite starting member
and a halving improvement above a positive threshold contains that threshold.
The initial prefactor need not be uniform over the geometric data. -/
theorem monotone_prefactor_bound_of_halving
    {Valid : ℝ → Prop} {B : ℝ} (hB : 0 < B)
    (hmono : ∀ {a b}, a ≤ b → Valid a → Valid b)
    (hstart : ∃ Z, 0 < Z ∧ Valid Z)
    (hhalf : ∀ Z, B < Z → Valid Z → Valid (Z / 2)) : Valid B := by
  by_contra hnot
  have hlarge {Z : ℝ} (hZ : Valid Z) : B < Z := by
    by_contra hn
    exact hnot (hmono (le_of_not_gt hn) hZ)
  obtain ⟨Z, hZ, hvalid⟩ := hstart
  have hall (n : ℕ) : Valid (Z * (1 / 2 : ℝ) ^ n) := by
    induction n with
    | zero => simpa only [pow_zero, mul_one] using hvalid
    | succ n ih =>
      have hh := hhalf _ (hlarge ih) ih
      convert hh using 1
      rw [pow_succ]
      ring
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hB hZ)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hsmall : Z * (1 / 2 : ℝ) ^ n < B := by
    have hh := (lt_div_iff₀ hZ).mp hn
    simpa only [mul_comm] using hh
  exact (not_lt_of_ge (hlarge (hall n)).le) hsmall

end RicciFlow.VolumeDichotomy
