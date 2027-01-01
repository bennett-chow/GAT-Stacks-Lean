/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.LinearCombination

/-!
# Restriction of the canonical cyclic character

For a positive divisor `e` of `d`, multiplication by `d / e` embeds the
residue group of order `e` into the one of order `d`. The canonical circle
characters commute with this inclusion, including at `e = 1`.
-/

namespace ZMod

open scoped Real

theorem toCircle_divisor_natCast {d e : ℕ} [NeZero d] [NeZero e]
    (he : e ∣ d) (k : ℕ) :
    toCircle (((d / e) * k : ℕ) : ZMod d) = toCircle (k : ZMod e) := by
  apply Subtype.ext
  rw [toCircle_natCast, toCircle_natCast, Nat.cast_mul]
  congr 1
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have he₀ : (e : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne e
  have hde : (d / e : ℕ) * (e : ℂ) = d := by exact_mod_cast Nat.div_mul_cancel he
  apply (div_eq_div_iff hd he₀).mpr
  linear_combination (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * hde

theorem toCircle_divisor_mul {d e : ℕ} [NeZero d] [NeZero e]
    (he : e ∣ d) (q : ZMod d) (k : ℕ) :
    toCircle (q * (((d / e) * k : ℕ) : ZMod d)) =
      toCircle (castHom he (ZMod e) q * (k : ZMod e)) := by
  conv_lhs => rw [← natCast_zmod_val q]
  conv_rhs => rw [← natCast_zmod_val q]
  simp only [map_natCast, ← Nat.cast_mul]
  rw [show q.val * (d / e * k) = d / e * (q.val * k) by ac_rfl]
  exact toCircle_divisor_natCast he (q.val * k)

end ZMod
