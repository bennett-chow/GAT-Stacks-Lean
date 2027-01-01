/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

/-! # Uniform division on the thickenings of a projective fiber

The projective degree is the exponent of A. The thickness is the exponent
of I. The two hypotheses on the associated graded ring use a common lower
bound d for the degree, independent of the layer. We retain this bound
throughout the induction on thickness, and then divide one factor at a time.
-/

namespace MMPCheck

variable {R : Type*} [CommRing R]

/-- Multiplication by h is injective on each layer in degrees at least d. -/
def LayerInjective (I A : Ideal R) (h : R) (d : ℕ) : Prop :=
  ∀ k n : ℕ, d ≤ n → ∀ x ∈ I ^ k * A ^ n,
    h * x ∈ I ^ (k + 1) * A ^ (n + 1) → x ∈ I ^ (k + 1) * A ^ n

/-- In each layer modulo h the torsion for the irrelevant ideal vanishes
in degrees at least d+1. The exponent s may depend on the form. -/
def LayerSaturated (I A : Ideal R) (h : R) (d : ℕ) : Prop :=
  ∀ k n : ℕ, d ≤ n → ∀ x ∈ I ^ k * A ^ (n + 1), ∀ s : ℕ,
    (∀ z ∈ A ^ s, ∃ u ∈ I ^ k * A ^ (s + n),
      z * x - h * u ∈ I ^ (k + 1) * A ^ (s + n + 1)) →
    ∃ y ∈ I ^ k * A ^ n, x - h * y ∈ I ^ (k + 1) * A ^ (n + 1)

variable {I A : Ideal R} {h : R} {d : ℕ}

private theorem mf_down {k n : ℕ} :
    I ^ (k + 1) * A ^ n ≤ I ^ k * A ^ n :=
  Ideal.mul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ _))

private theorem mf_mul {z x : R} {k n s : ℕ} (hz : z ∈ A ^ s)
    (hx : x ∈ I ^ k * A ^ n) : z * x ∈ I ^ k * A ^ (s + n) := by
  rw [pow_add, mul_left_comm]
  exact Ideal.mul_mem_mul hz hx

private theorem deg_mul {s n : ℕ} {z x : R} (hz : z ∈ A ^ s)
    (hx : x ∈ A ^ n) : z * x ∈ A ^ (s + n) := by
  rw [pow_add]
  exact Ideal.mul_mem_mul hz hx

private theorem mf_linear {k n : ℕ} {x : R} (hh : h ∈ A)
    (hx : x ∈ I ^ k * A ^ n) : h * x ∈ I ^ k * A ^ (n + 1) := by
  rw [pow_succ', mul_left_comm]
  exact Ideal.mul_mem_mul hh hx

/-- Cancellation at one fixed degree on every thickening. -/
theorem thick_cancel (inj : LayerInjective I A h d)
    (k : ℕ) {n : ℕ} (hn : d ≤ n) {x : R} (hx : x ∈ A ^ n)
    (he : h * x ∈ I ^ k * A ^ (n + 1)) : x ∈ I ^ k * A ^ n := by
  induction k with
  | zero => simpa using hx
  | succ k ih => exact inj k n hn x (ih (mf_down he)) he

/-- The left exactness needed on passage modulo h follows from cancellation
in the preceding degree. No degree is lost as the thickness increases. -/
theorem thick_divide (inj : LayerInjective I A h d)
    (sat : LayerSaturated I A h d) (k : ℕ) {n : ℕ} (hn : d ≤ n)
    {x : R} (hx : x ∈ A ^ (n + 1)) (s : ℕ)
    (he : ∀ z ∈ A ^ s, ∃ u ∈ A ^ (s + n),
      z * x - h * u ∈ I ^ k * A ^ (s + n + 1)) :
    ∃ y ∈ A ^ n, x - h * y ∈ I ^ k * A ^ (n + 1) := by
  induction k with
  | zero => exact ⟨0, (A ^ n).zero_mem, by simpa using hx⟩
  | succ k ih =>
    obtain ⟨y, hy, ey⟩ := ih fun z hz => by
      obtain ⟨u, hu, eu⟩ := he z hz
      exact ⟨u, hu, mf_down eu⟩
    have layer : ∀ z ∈ A ^ s, ∃ u ∈ I ^ k * A ^ (s + n),
        z * (x - h * y) - h * u ∈ I ^ (k + 1) * A ^ (s + n + 1) := by
      intro z hz
      obtain ⟨u, hu, eu⟩ := he z hz
      have hz' : z * (x - h * y) ∈ I ^ k * A ^ (s + n + 1) := by
        rw [Nat.add_assoc]
        exact mf_mul hz ey
      refine ⟨u - z * y, thick_cancel inj k (by omega : d ≤ s + n)
        ((A ^ (s + n)).sub_mem hu (deg_mul hz hy)) ?_, ?_⟩
      · rw [show h * (u - z * y) = z * (x - h * y) - (z * x - h * u) by ring]
        exact (I ^ k * A ^ (s + n + 1)).sub_mem hz' (mf_down eu)
      · rwa [show z * (x - h * y) - h * (u - z * y) = z * x - h * u by ring]
    obtain ⟨v, hv, ev⟩ := sat k n hn _ ey s layer
    refine ⟨y + v, (A ^ n).add_mem hy (Ideal.mul_le_right hv), ?_⟩
    rwa [mul_add, ← sub_sub]

/-- Powers of h can be cancelled without raising the lower bound. -/
theorem thick_cancel_pow (hh : h ∈ A) (inj : LayerInjective I A h d)
    (k N : ℕ) {n : ℕ} (hn : d ≤ n) {x : R} (hx : x ∈ A ^ n)
    (he : h ^ N * x ∈ I ^ k * A ^ (N + n)) : x ∈ I ^ k * A ^ n := by
  induction N with
  | zero => simpa using he
  | succ N ih =>
    rw [pow_succ', mul_assoc, Nat.succ_add] at he
    exact ih (thick_cancel inj k (by omega : d ≤ N + n)
      (deg_mul (Ideal.pow_mem_pow hh N) hx) he)

/-- A high-degree numerator locally divisible by h^N admits a quotient
of fixed degree n, independently of N and the thickness k. -/
theorem thick_divide_pow (hh : h ∈ A) (inj : LayerInjective I A h d)
    (sat : LayerSaturated I A h d) (k N : ℕ) {n : ℕ} (hn : d ≤ n)
    {x : R} (hx : x ∈ A ^ (N + n)) (s : ℕ)
    (he : ∀ z ∈ A ^ s, ∃ u ∈ A ^ (s + n),
      z * x - h ^ N * u ∈ I ^ k * A ^ (N + (s + n))) :
    ∃ y ∈ A ^ n, x - h ^ N * y ∈ I ^ k * A ^ (N + n) := by
  induction N generalizing x with
  | zero =>
    rw [Nat.zero_add] at hx
    exact ⟨x, hx, by simp⟩
  | succ N ih =>
    rw [Nat.succ_add] at hx ⊢
    have one : ∀ z ∈ A ^ s, ∃ u ∈ A ^ (s + (N + n)),
        z * x - h * u ∈ I ^ k * A ^ (s + (N + n) + 1) := by
      intro z hz
      obtain ⟨u, hu, eu⟩ := he z hz
      rw [Nat.add_left_comm s N]
      rw [pow_succ', mul_assoc, Nat.succ_add] at eu
      exact ⟨_, deg_mul (Ideal.pow_mem_pow hh N) hu, eu⟩
    obtain ⟨w, hw, ew⟩ := thick_divide inj sat k (by omega : d ≤ N + n) hx s one
    have rest : ∀ z ∈ A ^ s, ∃ u ∈ A ^ (s + n),
        z * w - h ^ N * u ∈ I ^ k * A ^ (N + (s + n)) := by
      intro z hz
      obtain ⟨u, hu, eu⟩ := he z hz
      have hw' := deg_mul hz hw
      rw [Nat.add_left_comm s N] at hw'
      refine ⟨u, hu, thick_cancel inj k (by omega : d ≤ N + (s + n))
        ((A ^ (N + (s + n))).sub_mem hw' (deg_mul (Ideal.pow_mem_pow hh N) hu)) ?_⟩
      rw [Nat.succ_add] at eu
      have ew' := mf_mul hz ew
      rw [← Nat.add_assoc, Nat.add_left_comm s N] at ew'
      rw [show h * (z * w - h ^ N * u) =
        (z * x - h ^ (N + 1) * u) - z * (x - h * w) by ring]
      exact (I ^ k * A ^ (N + (s + n) + 1)).sub_mem eu ew'
    obtain ⟨y, hy, ey⟩ := ih hw rest
    refine ⟨y, hy, ?_⟩
    rw [show x - h ^ (N + 1) * y = (x - h * w) + h * (w - h ^ N * y) by ring]
    exact (I ^ k * A ^ (N + n + 1)).add_mem ew (mf_linear hh ey)

end MMPCheck
