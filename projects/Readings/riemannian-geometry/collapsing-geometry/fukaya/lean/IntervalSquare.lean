/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An interval, a central extension and a square

These are components of a topological argument. The geometric construction,
identification of the end groups, homological calculations and compatibility of
the induced maps are in the accompanying written proof.
-/

namespace RicciFlow.IntervalSquare

/-- A loop with small angular error costs at most the angular difference plus the error,
after multiplication by the inverse winding rate. -/
theorem turn_cost (j θ u δ : ℝ) (hj : 0 < j) (hθ : |θ| ≤ Real.pi)
    (h : |j * u - θ| ≤ j * δ) : |u| ≤ Real.pi / j + δ := by
  rw [← sub_le_iff_le_add, le_div_iff₀ hj]
  have ht := abs_add_le (j * u - θ) θ
  rw [sub_add_cancel, abs_mul, abs_of_pos hj] at ht
  linarith

/-- The two inequalities at an end of positive group dimension. -/
theorem one_dimension (d r : ℕ) (he : d + r = 7) (hr : 0 < r) (hi : 6 ≤ d) :
    d = 6 ∧ r = 1 := by
  omega

/-- If an index two subgroup lies in the kernel of a nontrivial orientation character,
then it is the entire kernel. The cosets are supplied as an explicit decomposition. -/
theorem two_cosets {G : Type*} [Group G] (H : Subgroup G) (χ : G →* ℤˣ)
    (h : ∀ x ∈ H, χ x = 1) (v : G) (hv : χ v ≠ 1)
    (hd : ∀ x : G, x ∈ H ∨ ∃ y ∈ H, x = v * y) (x : G) :
    x ∈ H ↔ χ x = 1 := by
  refine ⟨h x, fun hx => ?_⟩
  rcases hd x with hy | ⟨y, hy, rfl⟩
  · exact hy
  · rw [map_mul, h y hy, mul_one] at hx
    exact (hv hx).elim

/-- Exchanging the two coordinates acts by minus one on the kernel of addition. -/
theorem exchange (a b : ℚ) (h : a + b = 0) :
    (b, a) = -(a, b) := by
  exact Prod.ext (show b = -a by linarith) (show a = -b by linarith)

/-- The known action on the sphere leaves no extra sign for the cyclic kernel. -/
theorem sign (e ψ x : ℚ) (he : e ≠ 0) (hx : x ≠ 0)
    (h : ψ * (e * x) = e * x) : ψ = 1 := by
  exact mul_right_cancel₀ (mul_ne_zero he hx) (h.trans (one_mul _).symm)

/-- Conjugation reversing one generator modulo central factors kills a central
commutation defect that is fixed by conjugation and has no order two. -/
theorem reverse_loop {G : Type*} [Group G] (p q z k l : G) (e : G ≃* G)
    (h : p * q = z * (q * p)) (hz : ∀ a, z * a = a * z)
    (hk : ∀ a, k * a = a * k) (hl : ∀ a, l * a = a * l)
    (hp : e p = k * p⁻¹) (hq : e q = l * q) (hf : e z = z)
    (ht : z * z = 1 → z = 1) : p * q = q * p := by
  have h₁ : q * p⁻¹ = z * (p⁻¹ * q) := by
    calc
      q * p⁻¹ = p⁻¹ * (p * q) * p⁻¹ := by group
      _ = z * (p⁻¹ * q) := by rw [h, ← mul_assoc, ← hz]; group
  have h₂ := congrArg e h
  simp only [map_mul, hp, hq, hf] at h₂
  have h₃ : p⁻¹ * q = z * (q * p⁻¹) := by
    apply mul_left_cancel (a := k * l)
    calc
      k * l * (p⁻¹ * q) = k * p⁻¹ * (l * q) := by
        rw [← mul_assoc, mul_assoc k l, hl p⁻¹, ← mul_assoc, mul_assoc]
      _ = z * (l * q * (k * p⁻¹)) := h₂
      _ = k * l * (z * (q * p⁻¹)) := by
        rw [← mul_assoc (l * q), ← hk, ← mul_assoc k l, ← mul_assoc, hz]
        simp only [mul_assoc]
        rw [← mul_assoc q z, ← hz q, mul_assoc z]
  have hz1 : z = 1 := by
    apply ht
    apply mul_right_cancel (b := p⁻¹ * q)
    rw [one_mul, mul_assoc, ← h₁, ← h₃]
  rw [h, hz1, one_mul]

/-- The five faces of the degree-three cochain in the cup-square calculation.
The hypotheses are the five face substitutions from the cocycle equations
in characteristic two. The algebra after the substitutions works in any ring. -/
theorem cup_faces {R : Type*} [CommRing R]
    (a012 a013 a014 a023 a024 a034 a124 a134 a234 b012 b013 b023 b123 b124 b134 b234 : R)
    (hb : b023 + b013 = b123 + b012) (hb' : b134 + b124 = b234 + b123)
    (ha : a134 + a013 + a034 + a014 = 0)
    (ha' : a124 + a024 + a014 = a012)
    (ha'' : a024 + a023 + a034 = a234) :
    a134 * b123 + a124 * b234 + (a034 * b023 + a024 * b234) +
      (a034 * b013 + a014 * b134) + (a024 * b012 + a014 * b124) +
      (a023 * b012 + a013 * b123) = a012 * b234 + a234 * b012 := by
  calc
    _ = a034 * (b023 + b013) + a014 * (b134 + b124) +
        (a134 + a013) * b123 + (a124 + a024) * b234 + (a024 + a023) * b012 := by ring
    _ = (a134 + a013 + a034 + a014) * b123 +
        (a124 + a024 + a014) * b234 + (a024 + a023 + a034) * b012 := by rw [hb, hb']; ring
    _ = _ := by rw [ha, ha', ha'', zero_mul, zero_add]

/-- A multiplicative injection cannot send a nonzero square to the zero square. -/
theorem square_obstruction {A B : Type*} [Mul A] [Zero A] [Mul B] [Zero B]
    (f : A → B) (hi : Function.Injective f) (hm : ∀ a b, f (a * b) = f a * f b)
    (h₀ : f 0 = 0) (x : A) (hx : x * x ≠ 0) (h : f x * f x = 0) : False := by
  exact hx (hi (by rw [hm, h, h₀]))

/-- The two plane components both reverse under the first unit translation. -/
theorem first_shift (x t : ℝ) :
    (Real.sin (Real.pi * (x + 1)), Real.sin (Real.pi * (x + 1 + t))) =
      (-Real.sin (Real.pi * x), -Real.sin (Real.pi * (x + t))) := by
  rw [show Real.pi * (x + 1 + t) = Real.pi * (x + t) + Real.pi by ring,
    mul_add, mul_one, Real.sin_add_pi, Real.sin_add_pi]

/-- The two components vanish together in a half-open square only at the origin. -/
theorem crossing (x t : ℝ) (hx : 0 ≤ x) (hx' : x < 1) (ht : 0 ≤ t) (ht' : t < 1) :
    Real.sin (Real.pi * x) = 0 ∧ Real.sin (Real.pi * (x + t)) = 0 ↔
      x = 0 ∧ t = 0 := by
  have test (y : ℝ) (hy : 0 ≤ y) (hy' : y < 1)
      (h : Real.sin (Real.pi * y) = 0) : y = 0 := by
    have p := Real.pi_pos
    have q := (Real.sin_eq_zero_iff_of_lt_of_lt
      (lt_of_lt_of_le (neg_neg_of_pos p) (mul_nonneg p.le hy))
      (by simpa using mul_lt_mul_of_pos_left hy' p)).mp h
    exact (mul_eq_zero.mp q).resolve_left p.ne'
  constructor
  · rintro ⟨a,b⟩
    have e := test x hx hx' a
    rw [e, zero_add] at b
    exact ⟨e, test t ht ht' b⟩
  · rintro ⟨rfl,rfl⟩
    simp

/-- Nonzero transverse determinant at the simultaneous zero. -/
theorem determinant : (Real.pi / 4) * (Real.pi / 4) - 0 * (Real.pi / 4) ≠ 0 := by
  rw [zero_mul, sub_zero]
  exact mul_ne_zero (div_ne_zero Real.pi_pos.ne' (by norm_num))
    (div_ne_zero Real.pi_pos.ne' (by norm_num))

end RicciFlow.IntervalSquare
