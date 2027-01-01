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

/-! # Comparing translations and testing a change of rank

We prove algebraic and numerical parts of the argument. The existence of
the covering actions and the geometric estimates are not formalized here.
-/

namespace RicciFlow.MixedActions

/-- The angular gap excludes all the proposed nontrivial returns. -/
theorem gap_test (e L d C b : ℝ) (hc : 0 ≤ C) (len : L ≤ 3 * d)
    (est : e ≤ C * L) (small : 3 * C * d < b) (alt : e = 0 ∨ b ≤ e) : e = 0 := by
  rcases alt with h | h
  · exact h
  · linarith [mul_le_mul_of_nonneg_left len hc]

/-- A power falling into the kernel suffices for a torsion free image. -/
theorem no_roots {A B : Type*} [Group A] [Group B]
    (f : A → B) (free : ∀ b : B, ∀ m : ℕ, 0 < m → b ^ m = 1 → b = 1)
    (power : ∀ a : A, ∀ m : ℕ, f (a ^ m) = f a ^ m)
    (a : A) (m : ℕ) (pos : 0 < m) (into : f (a ^ m) = 1) : f a = 1 := by
  rw [power] at into
  exact free _ m pos into

/-- A coordinate of the two time-one expansions. -/
theorem same_time (x v w r s K h : ℝ)
    (eq : x + v + r = x + w + s)
    (first : |r| ≤ K * h ^ 2) (second : |s| ≤ K * h ^ 2) :
    |v - w| ≤ 2 * K * h ^ 2 := by
  rw [abs_le] at first second ⊢
  constructor <;> linarith

/-- Right multiplication of the parameter by a common lattice element. -/
theorem same_lattice {G X : Type*} [Group G] (a b : G → X → X)
    (act : ∀ u v z, a (u * v) z = a u (a v z))
    (act' : ∀ u v z, b (u * v) z = b u (b v z))
    (g l : G)
    (deck : ∀ z, b l z = a l z) (x : X) :
    b (g * l) (a (g * l)⁻¹ x) = b g (a g⁻¹ x) := by
  rw [act', deck, ← act, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Substitution in the affine center formula. -/
theorem substitute {G X : Type*} [Group G] (a b : G → X → X)
    (act : ∀ u v z, a (u * v) z = a u (a v z))
    (act' : ∀ u v z, b (u * v) z = b u (b v z))
    (u v : G) (x : X) :
    b (u * v) (a (u * v)⁻¹ (a u x)) = b u (b v (a v⁻¹ x)) := by
  rw [act', ← act, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

/-- In class two the antisymmetric term vanishes at the mean.
The two displayed components are the horizontal coordinates. -/
theorem center_term {ι : Type*} (s : Finset ι) (x y w : ι → ℝ) (p q : ℝ)
    (hx : ∑ i ∈ s, w i * x i = p) (hy : ∑ i ∈ s, w i * y i = q) :
    ∑ i ∈ s, w i * (p * y i - q * x i) = 0 := by
  calc
    _ = ∑ i ∈ s, (p * (w i * y i) - q * (w i * x i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hy,
        mul_comm, sub_self]

/-- A quantitative inverse estimate for the small displacement. -/
theorem center_shift (v a K h : ℝ) (base : |a| ≤ K * h ^ 2)
    (change : |v - a| ≤ |v| / 2) : |v| ≤ 2 * K * h ^ 2 := by
  have hh : |v| ≤ |v - a| + |a| := by simpa only [sub_add_cancel] using abs_add_le (v - a) a
  linarith

/-- The unchanged coarse value on a mixed pair preserves its factor. -/
theorem preserve_factor {X Y Z : Type*} (f : X → Y) (g : X → Z)
    (k : Z → Y) (u : X → X) (x : X)
    (old : f (u x) = k (g (u x))) (fixed : f (u x) = f x) :
    f x = k ((g ∘ u) x) := by
  exact fixed.symm.trans old

/-- Later derivatives of a coarser cutoff cost no more. -/
theorem later_weight (s t : ℝ) (pos : 0 < t) (ordered : t ≤ s) (j : ℕ) :
    1 / s ^ j ≤ 1 / t ^ j := by
  exact one_div_le_one_div_of_le (pow_pos pos _) (pow_le_pow_left₀ pos.le ordered _)

/-- In coordinates the central contribution of the two orders of multiplication. -/
theorem commutator_area (u v y z : ℝ) :
    (z + u * (y + v)) - (z + u * y) = u * v := by
  ring

/-- The relation xy = zyx and centrality of z give the rectangular return. -/
theorem rectangle {G : Type*} [Group G] (x y z : G)
    (rel : x * y = z * (y * x)) (zx : z * x = x * z) (zy : z * y = y * z)
    (m n : ℕ) : x ^ m * y ^ n = z ^ (m * n) * (y ^ n * x ^ m) := by
  have step : ∀ j : ℕ, x * y ^ j = z ^ j * (y ^ j * x) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hz : y ^ j * z = z * y ^ j := (Commute.pow_left (show Commute y z from zy.symm) j).eq
      rw [pow_succ y, ← mul_assoc, ih, mul_assoc, mul_assoc, rel, ← mul_assoc (y ^ j), hz,
        mul_assoc z (y ^ j), ← mul_assoc (z ^ j), ← pow_succ, ← mul_assoc (y ^ j)]
  induction m with
  | zero => simp
  | succ m ih =>
    have hz : x * z ^ (m * n) = z ^ (m * n) * x :=
      (Commute.pow_right (show Commute x z from zx.symm) (m * n)).eq
    rw [pow_succ' x, mul_assoc, ih, ← mul_assoc, hz, mul_assoc, ← mul_assoc x, step,
      Nat.succ_mul, pow_add, mul_assoc, mul_assoc, mul_assoc]

/-- If the deck images commute, the central rectangle lifts closed. -/
theorem closed_center {G : Type*} [Group G] (x y z : G) (m : ℕ)
    (area : x ^ m * y ^ m = z ^ (m * m) * (y ^ m * x ^ m))
    (abelian : x ^ m * y ^ m = y ^ m * x ^ m) : z ^ (m * m) = 1 := by
  apply mul_right_cancel (b := y ^ m * x ^ m)
  rw [one_mul, ← area, abelian]

/-- A short lift is incompatible with the loop lower bound. -/
theorem short_center (rho b m L : ℝ) (pr : 0 < rho)
    (small : m ^ 2 * b < rho / 4)
    (loop : L ≤ 4 * m ^ 2 * b) (lower : 2 * rho ≤ L) : False := by
  linarith

/-- The height oscillation and a uniform second derivative bound force
a slope bound by testing a segment of length one hundredth. -/
theorem height_slope (v D : ℝ) (length : |v| / 100 - 4 / 10000 ≤ D)
    (osc : D ≤ 1 / 10000) : |v| < 1 / 8 := by
  linarith

/-- The height covector cannot be small on both rotated tangent planes. -/
theorem normal_rotation (a b c d : ℝ) (size : 1 / 4 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
    (ha : a ^ 2 ≤ 1 / 64) (hb : b ^ 2 ≤ 1 / 64)
    (hc : c ^ 2 ≤ 1 / 64) (hd : d ^ 2 ≤ 1 / 64) : False := by
  linarith

/-- Lifting a unit base vector to a graph with small vertical slope. -/
theorem graph_length (L t : ℝ) (pos : 0 ≤ L) (slope : |t| ≤ L / 8)
    (compare : L ^ 2 ≤ 2 * (1 + t ^ 2)) : L ≤ 2 := by
  rw [abs_le] at slope
  nlinarith [mul_nonneg (sub_nonneg.mpr slope.2) (by linarith : 0 ≤ L / 8 + t)]

end RicciFlow.MixedActions
