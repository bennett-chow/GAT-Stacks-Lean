/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Data.Int.ModEq

/-!
# Arithmetic of the eleven-eighths bound

The signature is an integer and the rank is a natural number. Divisibility of the
signature by sixteen and agreement of rank and signature modulo two turn the
eleven-eighths inequality into natural counts for blocks of rank twenty-two and two.
These are arithmetic statements; they assert no geometric realization.
-/

public section

namespace Smoothability.Arithmetic

/-- The eleven-eighths bound is equivalent to natural counts of rank-twenty-two
blocks and rank-two blocks, when the signature and rank have the required parity. -/
theorem eleven_eighths_iff_exists_counts (b : ℕ) (s : ℤ)
    (hs : (16 : ℤ) ∣ s) (hparity : (b : ℤ) ≡ s [ZMOD 2]) :
    11 * |s| ≤ 8 * (b : ℤ) ↔
      ∃ n r : ℕ, s.natAbs = 16 * n ∧ b = 22 * n + 2 * r := by
  obtain ⟨n, hn⟩ := Int.natCast_dvd.mp hs
  have hsn : |s| = 16 * (n : ℤ) := by
    rw [← Int.natCast_natAbs, hn]
    rfl
  change (b : ℤ) % 2 = s % 2 at hparity
  constructor
  · intro h
    refine ⟨n, (b - 22 * n) / 2, hn, ?_⟩
    omega
  · rintro ⟨n', r, hn', hb⟩
    have hnn : 16 * n = 16 * n' := hn.symm.trans hn'
    omega

/-- The two natural counts are forced by the rank and absolute signature. -/
theorem eleven_eighths_counts_unique {b a n r n' r' : ℕ}
    (ha : a = 16 * n) (hb : b = 22 * n + 2 * r)
    (ha' : a = 16 * n') (hb' : b = 22 * n' + 2 * r') :
    n = n' ∧ r = r' := by
  omega

/-- The equivalent parameters for the even form list have rank `16 * n + 2 * m`
and satisfy `3 * n ≤ m`. The conversion is `m = 3 * n + r`. -/
theorem eleven_eighths_iff_exists_hyperbolic_count (b : ℕ) (s : ℤ)
    (hs : (16 : ℤ) ∣ s) (hparity : (b : ℤ) ≡ s [ZMOD 2]) :
    11 * |s| ≤ 8 * (b : ℤ) ↔
      ∃ n m : ℕ, s.natAbs = 16 * n ∧ b = 16 * n + 2 * m ∧ 3 * n ≤ m := by
  rw [eleven_eighths_iff_exists_counts b s hs hparity]
  constructor
  · rintro ⟨n, r, hn, hb⟩
    exact ⟨n, 3 * n + r, hn, by omega, by omega⟩
  · rintro ⟨n, m, hn, hb, hm⟩
    exact ⟨n, m - 3 * n, hn, by omega⟩

end Smoothability.Arithmetic
