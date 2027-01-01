/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Calculations for a quantitative interior fibration

These statements check individual consequences of the geometric hypotheses in
the written argument. They do not construct a submersion.
-/

namespace RicciFlow.InteriorFibration

/-- An additive distortion error pays for replacing the distance in the
source by a distance between images in a boundary margin. -/
theorem margin_cost (a b d D ε : ℝ) (h : a ≤ b + d) (hD : d ≤ D + ε) :
    a - ε ≤ b + D := by
  linarith

/-- A curve on which a function decreases at unit speed cannot continue
for all positive times if every function value lies in the open ray. -/
theorem ray_obstruction {X : Type*} (f : X → ℝ) (c : ℝ → X) (hp : ∀ x, 0 < f x)
    (h : ∀ t, 0 ≤ t → f (c t) = f (c 0) - t) : False := by
  have he := h (f (c 0)) (hp _).le
  linarith [hp (c (f (c 0)))]

/-- Two upper distance estimates from a returning segment control both
signs of its initial scalar product with a long direction. -/
theorem returning_direction (u v L r : ℝ) (hu : u ≤ L) (hv : v ≤ L)
    (h : -(u + v) ≤ r) (hr : 0 ≤ r) :
    |u| ≤ L + r := by
  rw [abs_le]
  constructor <;> linarith

/-- Convert a pair of opposite distance measurements to a single error
estimate. The opposite-direction error is evaluated on the displacement. -/
theorem two_marks (w u v R t s : ℝ) (h₁ : u - w ≤ R) (h₂ : w + v ≤ R)
    (ho : -(u + v) ≤ 2 * t * s) :
    |w - u| ≤ R + t ^ 2 + s ^ 2 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (t - s)]

/-- The largest exponent loss in the mixed chain rule when at least two
factors have positive orders. -/
theorem mixed_orders {ι : Type*} (S : Finset ι) (r : ι → ℕ)
    (hr : ∀ i ∈ S, 1 ≤ r i) (hs : 2 ≤ S.card) :
    2 + ∑ i ∈ S, (r i - 2) ≤ ∑ i ∈ S, r i := by
  calc
    _ ≤ S.card + ∑ i ∈ S, (r i - 2) := Nat.add_le_add_right hs _
    _ = ∑ i ∈ S, (1 + (r i - 2)) := by simp [Finset.sum_add_distrib]
    _ ≤ _ := Finset.sum_le_sum fun i hi => by
      have := hr i hi
      omega

/-- Cancel the common scale in upper and lower packing bounds. -/
theorem packing_count (N c C V : ℝ) (hV : 0 < V)
    (h : N * (c * V) ≤ C * V) : N * c ≤ C := by
  rw [← mul_assoc] at h
  exact le_of_mul_le_mul_right h hV

/-- After differentiating a fiber integral identity, the denominator is
allowed to be arbitrarily small but stays positive. -/
theorem quotient_derivative (V u v q A B : ℝ) (hV : 0 < V)
    (he : u = q * V + v) (hu : |u| ≤ A * V) (hv : |v| ≤ B * V) :
    |q| ≤ A + B := by
  apply le_of_mul_le_mul_right _ hV
  have hq : |q * V| ≤ (A + B) * V := by
    rw [eq_sub_of_add_eq he.symm, add_mul]
    exact (abs_sub _ _).trans (add_le_add hu hv)
  rwa [abs_mul, abs_of_pos hV] at hq

/-- Control a single quadratic measurement from a convex average when
all pairs are close. -/
theorem average_error {ι : Type*} (S : Finset ι) (p w : ι → ℝ) (q ε : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hm : ∑ i ∈ S, w i = 1)
    (hp : ∀ i ∈ S, |p i - q| ≤ ε) :
    |(∑ i ∈ S, w i * p i) - q| ≤ ε := by
  have bounds : ∀ i ∈ S, w i * (-ε) ≤ w i * (p i - q) ∧
      w i * (p i - q) ≤ w i * ε := by
    intro i hi
    obtain ⟨lo, up⟩ := abs_le.mp (hp i hi)
    exact ⟨mul_le_mul_of_nonneg_left lo (hw i hi), mul_le_mul_of_nonneg_left up (hw i hi)⟩
  have lo := Finset.sum_le_sum (s := S) fun i hi => (bounds i hi).1
  have up := Finset.sum_le_sum (s := S) fun i hi => (bounds i hi).2
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm, one_mul] at lo up
  exact abs_le.mpr ⟨lo, up⟩

/-- The mismatch in the half squared distance cost is small if the two
distances are close at the sampling scale. -/
theorem anchor_residual (a b r ε : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : a + b ≤ 2 * r) (h : |a - b| ≤ ε) :
    |a ^ 2 / 2 - b ^ 2 / 2| ≤ r * ε := by
  have hb' := (abs_nonneg (a - b)).trans h
  have h₁ := mul_le_mul h hr (add_nonneg ha hb) hb'
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right (neg_le_abs (a - b)) (add_nonneg ha hb)]
  · nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (a - b)) (add_nonneg ha hb)]

/-- A positive lower Hessian bound on a ball excludes a boundary minimum
when the gradient at its center is sufficiently small. -/
theorem inward_minimum (a b τ ρ G : ℝ) (ht : 0 < τ) (hr : 0 < ρ)
    (hG : G ≤ τ * ρ / 4) (h : b ≥ a - G * ρ + τ * ρ ^ 2 / 2) :
    a < b := by
  nlinarith [mul_le_mul_of_nonneg_right hG hr.le, mul_pos ht (pow_pos hr 2)]

/-- At an intermediate displacement of size s the two quadratic errors and
the two value errors control the difference of the slopes. -/
theorem near_contact (A B a b u v s C K : ℝ) (hs : 0 < s)
    (h₀ : b - a ≤ C * s ^ 2) (h₁ : A - B ≤ C * s ^ 2)
    (hA : a - s * u - K * s ^ 2 ≤ A) (hB : B ≤ b - s * v + K * s ^ 2) :
    v - u ≤ 2 * (C + K) * s := by
  apply le_of_mul_le_mul_left _ hs
  nlinarith

end RicciFlow.InteriorFibration
