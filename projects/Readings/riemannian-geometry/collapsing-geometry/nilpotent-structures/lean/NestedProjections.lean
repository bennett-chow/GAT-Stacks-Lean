/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Some steps in constructing nested projections

These proofs concern numerical inequalities and maps of sets. In particular
they do not supply compactness, smoothness or any estimates for geodesics.
-/

namespace RicciFlow.NestedProjections

/-- Equality with the distance to the edge passes the weak test at any threshold. -/
theorem edge_test (a : ℝ) (ha : 0 < a) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ u ≤ min a u ∧ ¬ u < min a u := by
  have hp : 0 < min a 1 := lt_min ha (by norm_num)
  refine ⟨min a 1 / 2, by linarith, ?_, le_min ?_ le_rfl, not_lt.mpr (min_le_right _ _)⟩
  · linarith [min_le_right a (1 : ℝ)]
  · linarith [min_le_left a (1 : ℝ)]

/-- Moving each partner inward costs at most twice the radial error. -/
theorem window_restriction (r s a b e : ℝ) (h : |r - s| ≤ e)
    (hr : |r - a| ≤ e) (hs : |s - b| ≤ e) : |a - b| ≤ 3 * e := by
  rw [abs_le] at h hr hs ⊢
  constructor <;> linarith

/-- A bounded count at one lower dimension conflicts with the count in a fixed chart.
The parameter d represents the lower power of the separation. -/
theorem packing_gap (s d c C m : ℝ) (hs : 0 < s)
    (small : C * s < c) (lower : c ≤ m * (d * s)) (upper : m * d ≤ C) : False := by
  linarith [mul_le_mul_of_nonneg_right upper hs.le]

/-- The scalar variance identity with weights summing to one.
One can sum over the coordinates of a velocity vector. -/
theorem mean_square {ι : Type*} (s : Finset ι) (w v : ι → ℝ) (a : ℝ)
    (hw : ∑ i ∈ s, w i = 1) (ha : ∑ i ∈ s, w i * v i = a) :
    ∑ i ∈ s, w i * (v i - a) ^ 2 = (∑ i ∈ s, w i * (v i) ^ 2) - a ^ 2 := by
  calc
    _ = ∑ i ∈ s, (w i * v i ^ 2 - 2 * a * (w i * v i) + a ^ 2 * w i) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ha, hw]
      ring

/-- The end errors are paid once, while only the smaller increments accumulate. -/
theorem join_means (a : ℕ → ℝ) (x y h b : ℝ) (n : ℕ)
    (left : x - a 0 ≤ b) (right : a n - y ≤ b)
    (step : ∀ i < n, a i - a (i + 1) ≤ h) : x - y ≤ 2 * b + n * h := by
  have sum : a 0 - a n ≤ n * h := by
    clear left right
    induction n with
    | zero => simp
    | succ n ih =>
      have aux := ih fun i hi => step i (Nat.lt_succ_of_lt hi)
      rw [Nat.cast_succ]
      linarith [step n (Nat.lt_succ_self n)]
  linarith

/-- The image of a full preimage gives precisely the transition preimage. -/
theorem transition_preimage {X Y Z : Type*} (f : X → Y) (g : X → Z) (k : Z → Y)
    (onto : Function.Surjective g) (factor : ∀ x, k (g x) = f x) (s : Set Y) :
    k ⁻¹' s = g '' (f ⁻¹' s) := by
  ext z
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := onto z
    exact ⟨x, show f x ∈ s by rw [← factor x]; exact h, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact show k (g x) ∈ s by rw [factor]; exact hx

/-- A factor and a surjection determine the composition law on a triple. -/
theorem triple_factors {X Y Z W : Type*} (f : X → Y) (g : X → Z) (h : X → W)
    (a : Z → Y) (b : W → Z) (c : W → Y) (onto : Function.Surjective h)
    (fg : ∀ x, a (g x) = f x) (gh : ∀ x, b (h x) = g x)
    (fh : ∀ x, c (h x) = f x) : a ∘ b = c := by
  funext w
  obtain ⟨x, rfl⟩ := onto w
  exact (congrArg a (gh x)).trans ((fg x).trans (fh x).symm)

/-- A map respecting constant data on each level is unchanged on a triple overlap. -/
theorem relative_mean {X Y Z W : Type*} (f : X → Y) (g : X → Z) (h : X → W)
    (avg : W → Y) (x : X)
    (fg : ∀ y, g y = g x → f y = f x) (gh : ∀ y, h y = h x → g y = g x)
    (fixed : (∀ y, h y = h x → f y = f x) → avg (h x) = f x) : avg (h x) = f x := by
  exact fixed fun y hy => fg y (gh y hy)

/-- Changing all maps in the finer part by the same precomposition preserves nesting. -/
theorem common_change {X Y Z : Type*} (f : X → Y) (g : X → Z) (u : X → X)
    (nest : ∀ x y, g x = g y → f x = f y) :
    ∀ x y, (g ∘ u) x = (g ∘ u) y → (f ∘ u) x = (f ∘ u) y := by
  exact fun x y h => nest (u x) (u y) h

/-- The factor equation at both ends of a lifted path preserves an earlier factor. -/
theorem keep_factor {X Y Z : Type*} (k : Y → Z) (h : X → Z) (f : X → Y)
    (u : X → X) (x : X) (b : Y) (initial : k (f (u x)) = h (u x))
    (lift : f (u x) = b) (fixed : k b = h x) : h (u x) = h x := by
  exact initial.symm.trans ((congrArg k lift).trans fixed)

/-- If a relabeling matches the good map to the old factor,
the good map becomes the new exact transition. -/
theorem change_target {X Y Z : Type*} (f : X → Y) (g : X → Z)
    (q H : Z → Y) (u : Z → Z) (factor : ∀ x, q (g x) = f x)
    (move : ∀ y, H (u y) = q y) : H ∘ (u ∘ g) = f := by
  funext x
  exact (move (g x)).trans (factor x)

end RicciFlow.NestedProjections
