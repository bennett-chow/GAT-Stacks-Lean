/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparisons and equivariant centers

The averaging operation in the first implication is supplied. Its construction,
the regularity of the center and the geometric estimates for the kernel are separate.
-/

namespace RicciFlow.EquivariantFibration

/-- A close matching of two lists bounds the error in their unnormalized sums. -/
theorem matched_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (f : ι → ℝ) (g : κ → ℝ) (δ : ℝ) (close : ∀ i, |f i - g (e i)| ≤ δ) :
    |(∑ i, f i) - ∑ j, g j| ≤ Fintype.card ι * δ := by
  rw [← Equiv.sum_comp e g, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ close i)

/-- Right translation on the parameter makes the simultaneous energy invariant. -/
theorem simultaneous_energy {G X Y : Type*} [Monoid G] [MulAction G X] [MulAction G Y]
    (A : (G → ℝ) → ℝ) (right : ∀ (u : G → ℝ) (g : G), A (fun k ↦ u (k * g)) = A u)
    (E : X → Y → ℝ) (g : G) (x : X) (y : Y) :
    A (fun k ↦ E (k • g • x) (k • g • y)) = A (fun k ↦ E (k • x) (k • y)) := by
  simpa only [mul_smul] using right (fun k ↦ E (k • x) (k • y)) g

/-- Unique global minimizers of an invariant family transform equivariantly. -/
theorem equivariant_minimum {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    (E : X → Y → ℝ) (f : X → Y) (inv : ∀ (g : G) x y, E (g • x) (g • y) = E x y)
    (least : ∀ x y, E x (f x) ≤ E x y)
    (unique : ∀ x y, E x y ≤ E x (f x) → y = f x) (g : G) (x : X) :
    f (g • x) = g • f x := by
  apply Eq.symm
  apply unique
  rw [inv]
  have h := inv g x (g⁻¹ • f (g • x))
  rw [smul_inv_smul] at h
  rw [h]
  exact least _ _

/-- Error in the displacement of a specified group element. -/
theorem displacement_gap {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (h : X → Y) (a : X → X) (b : Y → Y) (δ ε : ℝ)
    (metric : ∀ x z, |dist (h x) (h z) - dist x z| ≤ δ)
    (action : ∀ x, dist (h (a x)) (b (h x)) ≤ ε) (x : X) :
    |dist (h x) (b (h x)) - dist x (a x)| ≤ δ + ε := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp (metric x (a x))
  have h₃ := dist_triangle (h x) (h (a x)) (b (h x))
  have h₄ := dist_triangle (h x) (b (h x)) (h (a x))
  rw [dist_comm (b (h x))] at h₄
  exact abs_le.mpr (by constructor <;> linarith [action x])

/-- Moving a rough map by at most a uniform error costs that error at both ends. -/
theorem change_map {X Y : Type*} [MetricSpace Y]
    (h k : X → Y) (a : X → X) (b : Y → Y) (δ ε : ℝ)
    (iso : Isometry b) (action : ∀ x, dist (h (a x)) (b (h x)) ≤ δ)
    (close : ∀ x, dist (k x) (h x) ≤ ε) (x : X) :
    dist (k (a x)) (b (k x)) ≤ δ + 2 * ε := by
  have ht := dist_triangle (h (a x)) (b (h x)) (b (k x))
  rw [iso.dist_eq, dist_comm (h x)] at ht
  linarith [action x, close x, close (a x), dist_triangle (k (a x)) (h (a x)) (b (k x))]

/-- The graph of an exactly equivariant map gives the same distortion bound
on orbit minima. The two minimizing group elements need not coincide. -/
theorem orbit_distortion {G X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [SMul G X] [SMul G Y] (f : X → Y) (δ : ℝ)
    (action : ∀ (g : G) x, f (g • x) = g • f x)
    (metric : ∀ x z, |dist (f x) (f z) - dist x z| ≤ δ)
    (x z : X) (a b : G) (lo : ∀ g : G, dist x (a • z) ≤ dist x (g • z))
    (hi : ∀ g : G, dist (f x) (b • f z) ≤ dist (f x) (g • f z)) :
    |dist (f x) (b • f z) - dist x (a • z)| ≤ δ := by
  have h₁ := metric x (a • z)
  have h₂ := metric x (b • z)
  rw [action] at h₁ h₂
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1, lo b, hi a])

/-- Integrating lower and upper derivative bounds along the segment to the
center controls the distance by the norm of the balance in both directions. -/
theorem balance_distance {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : V) (d : ℝ) (unit : ‖u‖ = 1) (lower : d / 2 ≤ inner ℝ v u)
    (upper : ∀ w : V, ‖w‖ = 1 → inner ℝ v w ≤ 2 * d) :
    ‖v‖ / 2 ≤ d ∧ d ≤ 2 * ‖v‖ := by
  have h := real_inner_le_norm v u
  rw [unit, mul_one] at h
  refine ⟨?_, by linarith⟩
  by_cases hv : v = 0
  · subst v
    simp only [inner_zero_left, norm_zero] at *
    linarith [upper u unit]
  have hp := norm_pos_iff.mpr hv
  have hw : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg v), inv_mul_cancel₀ hp.ne']
  have ha := upper _ hw
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ hp.ne', one_mul] at ha
  linarith

/-- A small operator error in the implicit equation preserves the model on a vector. -/
theorem implicit_error {V : Type*} [NormedAddCommGroup V] (a u : V) (e r : ℝ)
    (hr : 0 ≤ r) (err : ‖u - a‖ ≤ e + r * ‖u‖) (small : r ≤ 1 / 2) :
    ‖u - a‖ ≤ 2 * (e + r * ‖a‖) := by
  have h := norm_le_norm_sub_add u a
  linarith [mul_le_mul_of_nonneg_left h hr,
    mul_le_mul_of_nonneg_right small (norm_nonneg (u - a))]

/-- Subtraction of a constant sample before differentiating a normalized average.
Here the three triples are values and first and second derivatives along one curve. -/
theorem centered_second (z z₁ z₂ s s₁ s₂ f f₁ f₂ c : ℝ)
    (value : s = z * f) (first : s₁ = z₁ * f + z * f₁)
    (second : s₂ = z₂ * f + 2 * z₁ * f₁ + z * f₂) :
    (s - z * c = z * (f - c)) ∧
    s₁ - z₁ * c = z₁ * (f - c) + z * f₁ ∧
    s₂ - z₂ * c = z₂ * (f - c) + 2 * z₁ * f₁ + z * f₂ := by
  rw [value, first, second]
  constructor
  · ring
  · constructor <;> ring

/-- Polarization recovers a coordinate from two squared lengths, with errors. -/
theorem squared_tests (p q r a b c t : ℝ) (hp : |p - a| ≤ t)
    (hq : |q - b| ≤ t) (hr : |r - c| ≤ t) :
    |(p + q - r) / 2 - (a + b - c) / 2| ≤ 3 * t / 2 := by
  obtain ⟨p₁, p₂⟩ := abs_le.mp hp
  obtain ⟨q₁, q₂⟩ := abs_le.mp hq
  obtain ⟨r₁, r₂⟩ := abs_le.mp hr
  exact abs_le.mpr (by constructor <;> linarith)

end RicciFlow.EquivariantFibration
