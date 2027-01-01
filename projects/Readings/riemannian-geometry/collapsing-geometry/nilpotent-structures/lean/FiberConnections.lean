/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Algebra for the affine structures on small fibers

We check the array identities and several estimates in the written argument.
The existence of the parallel coframe and the geometric estimates on its
coefficients are separate results.
-/

namespace RicciFlow.FiberConnections

/-- The cyclic reindexing of a finite three-index array preserves its sum. -/
theorem cyclic_sum {ι : Type*} (s : Finset ι) (f : ι → ι → ι → ℝ) :
    (∑ a ∈ s, ∑ i ∈ s, ∑ j ∈ s, f i j a) = ∑ a ∈ s, ∑ i ∈ s, ∑ j ∈ s, f a i j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

/-- A cyclic product is the negative trace of an adjoint square after
summation. The trace condition is given separately for each generator. -/
theorem cyclic_trace {ι : Type*} (s : Finset ι) (b : ι → ι → ι → ℝ)
    (skew : ∀ a i j, b a i j = -b a j i)
    (tr : ∀ j ∈ s, (∑ a ∈ s, ∑ i ∈ s, b a j i * b i j a) = 0) :
    (∑ a ∈ s, ∑ i ∈ s, ∑ j ∈ s, b a i j * b i j a) = 0 := by
  rw [← cyclic_sum s (fun a i j => b a i j * b i j a)]
  apply Finset.sum_eq_zero
  intro j hj
  have hn : -(∑ a ∈ s, ∑ i ∈ s, b a j i * b i j a) = 0 := by rw [tr j hj, neg_zero]
  refine Eq.trans ?_ hn
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [skew a i j, neg_mul]

/-- Four times the ordered square norm of the Koszul array is three times
the ordered square norm of a skew bracket with zero adjoint square traces. -/
theorem koszul_energy {ι : Type*} (s : Finset ι) (b : ι → ι → ι → ℝ)
    (skew : ∀ a i j, b a i j = -b a j i)
    (tr : ∀ j ∈ s, (∑ a ∈ s, ∑ i ∈ s, b a j i * b i j a) = 0) :
    4 * (∑ a ∈ s, ∑ i ∈ s, ∑ j ∈ s, ((b a i j - b i j a + b j a i) / 2) ^ 2) =
      3 * (∑ a ∈ s, ∑ i ∈ s, ∑ j ∈ s, (b a i j) ^ 2) := by
  have h₀ := cyclic_trace s b skew tr
  have h₁ := cyclic_sum s (fun a i j => b a i j * b i j a)
  have h₂ := cyclic_sum s (fun a i j => b i j a * b j a i)
  have h₃ := cyclic_sum s (fun a i j => (b a i j) ^ 2)
  have h₄ := cyclic_sum s (fun a i j => (b i j a) ^ 2)
  have expand (x y z : ℝ) :
      4 * ((x - y + z) / 2) ^ 2 =
        x ^ 2 + y ^ 2 + z ^ 2 - 2 * (x*y) - 2 * (y*z) + 2 * (z*x) := by ring
  simp only [Finset.mul_sum, expand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum]
  linarith

/-- The error is symmetric in the last two indices and nearly skew in
the outer indices. Three applications of the skew bound suffice. -/
theorem three_interchanges {ι : Type*} (p : ι → ι → ι → ℝ) (e : ℝ)
    (symm : ∀ a i j, p a i j = p a j i)
    (skew : ∀ a i j, |p a i j + p j i a| ≤ e) (a i j : ι) :
    |p a i j| ≤ 3 * e / 2 := by
  obtain ⟨l₁, u₁⟩ := abs_le.mp (skew a j i)
  obtain ⟨l₂, u₂⟩ := abs_le.mp (skew i a j)
  obtain ⟨l₃, u₃⟩ := abs_le.mp (skew j i a)
  rw [abs_le]
  constructor <;> linarith [symm a i j, symm i j a, symm j a i]

/-- The coefficient gap after two small losses still pays for the
ordered bracket square in curvature units. -/
theorem energy_gap (b t k c : ℝ) (hb : 0 ≤ b)
    (koszul : 4 * k = 3 * b) (lower : k ≤ (17 / 16) * t)
    (upper : t ≤ (9 / 16) * b + c) : b ≤ 8 * c := by
  linarith

/-- The projected solve has a small perturbation of the identity in
the operation of testing against an almost constant three-form. -/
theorem jacobi_test (j e a : ℝ) (hj : 0 ≤ j) (he : 0 ≤ e) (ha : 0 ≤ a)
    (small : a ≤ 1 / 2) (bound : (1 - a) * j ^ 2 ≤ a * e * j) :
    j ≤ 2 * a * e := by
  rcases hj.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (mul_nonneg (by norm_num) ha) he
  apply le_of_mul_le_mul_right _ h
  nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg j)]

/-- Orthogonality and a gap force both parts of the residual to vanish. -/
theorem zero_residual (x y d r c : ℝ) (hc : c < 1)
    (gap : x ^ 2 + y ^ 2 ≤ d ^ 2 + r ^ 2)
    (bound : d ^ 2 + r ^ 2 ≤ c * (x ^ 2 + y ^ 2)) : x = 0 ∧ y = 0 := by
  have hz : x ^ 2 + y ^ 2 ≤ 0 := by
    by_contra! hp
    linarith [mul_lt_mul_of_pos_right hc hp]
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]

/-- A constant adjustment is unique once the mean constraint and the
linear estimate have been imposed. -/
theorem absorb_difference (w b c : ℝ) (hw : 0 ≤ w) (hb : 0 ≤ b) (hc : c < 1)
    (bound : w + b ≤ c * (w + b)) : w = 0 ∧ b = 0 := by
  have hz : w + b ≤ 0 := by
    by_contra! hp
    linarith [mul_lt_mul_of_pos_right hc hp]
  constructor <;> linarith

/-- The diameter unit cancels the apparent singularity in the bracket
term after differentiating in a base parameter. -/
theorem parameter_loss (w l d a C : ℝ) (hw : 0 ≤ w) (hl : 0 ≤ l) (hd : 0 < d)
    (ha : a ≤ 1 / 2) (bound : w + d * l ≤ C * d + a * (w + d * l)) :
    w ≤ 2 * C * d ∧ l ≤ 2 * C := by
  have hp := mul_nonneg hd.le hl
  have h := mul_le_mul_of_nonneg_right ha (add_nonneg hw hp)
  constructor
  · linarith
  · apply le_of_mul_le_mul_left _ hd
    linarith

/-- The graph transform maps its proposed closed ball to itself. -/
theorem graph_bound (a : ℝ) (ha : 0 ≤ a) (hs : a ≤ 1 / 32) :
    a * (1 + 4 * a + 4 * a ^ 2) ≤ 2 * a := by
  have h : a ^ 2 ≤ a := by nlinarith
  rw [mul_comm 2 a]
  apply mul_le_mul_of_nonneg_left _ ha
  linarith

/-- The center of a small finite orbit must lie in the smaller ball
once the comparison with the starting center is available. -/
theorem orbit_cost (r q e : ℝ) (hr : 0 < r)
    (up : e ≤ (r / 8) ^ 2) (lo : r / 2 ≤ q → (3 * r / 8) ^ 2 ≤ e) :
    q < r / 2 := by
  by_contra! h
  nlinarith [lo h, sq_pos_of_pos hr]

end RicciFlow.FiberConnections
