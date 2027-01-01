/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Codex
-/
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# One relation in a subgroup of a Baumslag–Solitar group with a commuting letter

The relation on x and y is the only defining relation needed in the ambient
group. The word can also contain arbitrary letters commuting with y. In the
application these include y, its inverse, and the meridian u. The subgroup
need contain only the word, y, and x^n. No extension of a homomorphism out
of this subgroup to the ambient group is assumed. No topology is formalized.
-/
namespace MillerSchupp.WordTransport

variable {G H Q : Type*} [Group G] [Group H] [Group Q] {x y v : G}

/-- A group element with a word expression having i negative and j positive
x letters. Other letters can be any elements centralizing y. -/
inductive Expression (x y : G) : G → ℕ → ℕ → Prop
  | empty : Expression x y 1 0 0
  | neutral {z w : G} {i j : ℕ} : Commute z y → Expression x y w i j →
      Expression x y (z * w) i j
  | neg {w : G} {i j : ℕ} : Expression x y w i j → Expression x y (x⁻¹ * w) (i + 1) j
  | pos {w : G} {i j : ℕ} : Expression x y w i j → Expression x y (x * w) i (j + 1)

private theorem cp (s t : G) (n : ℕ) :
    (s * t * s⁻¹) ^ n = s * t ^ n * s⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, pow_succ]; group

private theorem compose {z : G} {a b c d : ℕ}
    (hz : z * y ^ a * z⁻¹ = y ^ b) (hv : v * y ^ c * v⁻¹ = y ^ d) :
    (z * v) * y ^ (c * a) * (z * v)⁻¹ = y ^ (d * b) := by
  calc
    _ = z * (v * y ^ c * v⁻¹) ^ a * z⁻¹ := by rw [cp, pow_mul]; group
    _ = z * (y ^ a) ^ d * z⁻¹ := by rw [hv, ← pow_mul, ← pow_mul, Nat.mul_comm d]
    _ = y ^ (d * b) := by rw [← cp, hz, ← pow_mul, Nat.mul_comm b]

/-- Power transport for a word, irrespective of the order of its letters. -/
theorem transport {a b i j : ℕ} (r : x⁻¹ * y ^ a * x = y ^ b) (w : Expression x y v i j) :
    v * y ^ (a ^ i * b ^ j) * v⁻¹ = y ^ (b ^ i * a ^ j) := by
  induction w with
  | empty => simp
  | @neutral z w i j h _ ih =>
    calc
      _ = z * (w * y ^ (a ^ i * b ^ j) * w⁻¹) * z⁻¹ := by group
      _ = y ^ (b ^ i * a ^ j) := by rw [ih, (h.pow_right _).eq]; group
  | @neg w i j _ ih =>
    have h : x⁻¹ * y ^ a * (x⁻¹)⁻¹ = y ^ b := by rw [inv_inv, r]
    rw [pow_succ a, pow_succ b,
        show a ^ i * a * b ^ j = a ^ i * b ^ j * a by ring,
        show b ^ i * b * a ^ j = b ^ i * a ^ j * b by ring]
    exact compose h ih
  | @pos w i j _ ih =>
    have h : x * y ^ b * x⁻¹ = y ^ a := by rw [← r]; group
    rw [pow_succ b, pow_succ a, ← mul_assoc, ← mul_assoc]
    exact compose h ih

private theorem pure (x y : G) (s : ℕ) : Expression x y (x ^ s) 0 s := by
  induction s with
  | zero => rw [pow_zero]; exact .empty
  | succ s ih => rw [pow_succ']; exact .pos ih

private theorem remove {z t : Q} {A B : ℕ} (hc : Nat.Coprime A B)
    (hm : z ^ (A * B) = 1) (ht : t * z ^ B * t⁻¹ = z ^ A) : z = 1 := by
  have ha : z ^ (A * A) = 1 := by
    rw [pow_mul, ← ht, cp, ← pow_mul, Nat.mul_comm B, hm]; group
  have hb : z ^ (B * B) = 1 := by
    have h : t * z ^ (B * B) * t⁻¹ = 1 := by
      rw [pow_mul, ← cp, ht, ← pow_mul, hm]
    calc
      _ = t⁻¹ * (t * z ^ (B * B) * t⁻¹) * t := by group
      _ = 1 := by rw [h]; group
  have hcop : Nat.Coprime (A * A) (B * B) := by
    simpa only [pow_two] using (hc.pow_left 2).pow_right 2
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb)
  rw [hcop.gcd_eq_one] at hd
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)

/-- Killing one word of x-exponent -1 in the subgroup kills y. -/
theorem oneLift {m n j : ℕ} (r : x⁻¹ * y ^ m * x = y ^ (m + 1)) (hn : 0 < n)
    (w : Expression x y v (j + 1) j)
    (inc : H →* G) (hi : Function.Injective inc)
    (Y W T : H) (hy : inc Y = y) (hw : inc W = v) (ht : inc T = x ^ n)
    (f : H →* Q) (hf : f W = 1) : f Y = 1 := by
  let M := (m * (m + 1)) ^ j
  let s := n * j
  have h1 : W * Y ^ (M * m) * W⁻¹ = Y ^ (M * (m + 1)) := by
    apply hi
    simp only [map_mul, map_pow, map_inv, hw, hy]
    have h := transport r w
    rw [show m ^ (j + 1) * (m + 1) ^ j = M * m by unfold M; rw [mul_pow, pow_succ]; ring,
        show (m + 1) ^ (j + 1) * m ^ j = M * (m + 1) by unfold M; rw [mul_pow, pow_succ]; ring] at h
    exact h
  have h2 : T ^ j * Y ^ ((m + 1) ^ s) * (T ^ j)⁻¹ = Y ^ (m ^ s) := by
    apply hi
    simp only [map_mul, map_inv, map_pow, hy, ht, ← pow_mul x]
    simpa only [pow_zero, one_mul] using transport r (pure x y s)
  have h3 := congrArg f h1
  have h4 := congrArg f h2
  simp only [map_mul, map_pow, map_inv, hf, inv_one, one_mul, mul_one] at h3 h4
  rw [Nat.mul_add, Nat.mul_one, pow_add] at h3
  have h5 : f Y ^ M = 1 := mul_left_cancel (h3.symm.trans (mul_one _).symm)
  have h6 : f Y ^ (m ^ s * (m + 1) ^ s) = 1 := by
    rw [← mul_pow]
    obtain ⟨c, hc⟩ := Nat.pow_dvd_pow (m * (m + 1)) (Nat.le_mul_of_pos_left j hn)
    unfold s
    rw [hc, pow_mul, h5, one_pow]
  have hcop : Nat.Coprime m (m + 1) := by simp
  exact remove ((hcop.pow_left s).pow_right s) h6 h4

#print axioms transport
#print axioms oneLift
end MillerSchupp.WordTransport
