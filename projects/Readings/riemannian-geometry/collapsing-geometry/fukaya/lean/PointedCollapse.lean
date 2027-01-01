/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pointed comparison, orbit strata and counting classes

The text supplies the charts, limiting jets, homology maps and their filtrations.
Here we prove metric estimates, implications about the linear data, and the
filtered dimension estimate with a separate linear map at each step.
-/

namespace RicciFlow.PointedCollapse
open Module

/-- A single ball radius cannot make both side contacts when half periods differ. -/
theorem distinct_contacts (a b r : ℝ) (h : a < b) : ¬ (r = a ∧ r = b) := by
  rintro ⟨rfl, eq⟩
  exact h.ne eq

/-- A translating mark correction in a vector chart has a lower Lipschitz bound. -/
theorem move_mark {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : V → ℝ) (L : ℝ) (u x y : V)
    (h : |χ x - χ y| ≤ L * ‖x - y‖) :
    (1 - L * ‖u‖) * ‖x - y‖ ≤ ‖(x - χ x • u) - (y - χ y • u)‖ := by
  have e : (x - χ x • u) - (y - χ y • u) = (x - y) - (χ x - χ y) • u := by
    rw [sub_smul]
    abel
  rw [e]
  have a := norm_sub_norm_le (x - y) ((χ x - χ y) • u)
  rw [norm_smul, Real.norm_eq_abs] at a
  linarith [mul_le_mul_of_nonneg_right h (norm_nonneg u)]

/-- A short competitor starting in the inner tube stays in the larger one. -/
theorem tube_margin {X : Type*} [MetricSpace X] (x y z : X) (A : ℝ)
    (h : 1 ≤ A) (hx : dist x z ≤ A + 1) (hy : dist y x ≤ 2 * (A + 1) + 1) :
    dist y z < 10 * A := by
  linarith [dist_triangle y x z]

/-- The squared distance table for a pair of unit vectors forces orthogonality. -/
theorem distance_table {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y : V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ‖x - y‖ ^ 2 = 2) :
    inner ℝ x y = 0 := by
  rw [norm_sub_sq_real, hx, hy] at h
  linarith

/-- A unique minimizing correction is fixed by each symmetry preserving the cost. -/
theorem fixed_minimum {V : Type*} (E : V → ℝ) (u : V) (g : V → V)
    (unique : ∀ z, E z ≤ E u → z = u) (invariant : ∀ z, E (g z) = E z) :
    g u = u := by
  exact unique (g u) (invariant u).le

/-- A normalized jet perpendicular to a subspace gives a strictly larger dimension. -/
theorem extra_jet {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (S T : Submodule ℝ V) (h : S ≤ T)
    (v : V) (hv : v ∈ T) (unit : ‖v‖ = 1) (perp : ∀ u ∈ S, inner ℝ v u = 0) :
    finrank ℝ S < finrank ℝ T := by
  have nv : v ≠ 0 := by
    intro e
    simp [e] at unit
  have ne : S ≠ T := by
    intro same
    exact (inner_self_ne_zero.mpr nv) (perp v (same.symm ▸ hv))
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h ne)

/-- A tube containing a small intersection fits inside the enlarged intersection. -/
theorem intersection_tube {X I : Type*} [MetricSpace X] (c : I → X)
    (s : Set I) (nonempty : s.Nonempty) (x : X) (r R : ℝ) (hr : r < R / 4)
    (h : ∀ i ∈ s, dist x (c i) < r) (U : Set X)
    (innerBall : Metric.ball x (2 * r) ⊆ U) (outerBall : U ⊆ Metric.ball x (R / 2)) :
    {z | ∀ i ∈ s, dist z (c i) < r} ⊆ U ∧
      U ⊆ {z | ∀ i ∈ s, dist z (c i) < R} := by
  obtain ⟨j, hj⟩ := nonempty
  have hr0 := lt_of_le_of_lt dist_nonneg (h j hj)
  constructor
  · intro z hz
    apply innerBall
    rw [Metric.mem_ball]
    have a := dist_triangle z (c j) x
    rw [dist_comm (c j) x] at a
    linarith [hz j hj, h j hj]
  · intro z hz i hi
    linarith [Metric.mem_ball.mp (outerBall hz), h i hi, dist_triangle z x (c i)]

/-- One rank cost. The vectors killed by the test remain in the next subspace. -/
theorem rank_step {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    (S T : Submodule K V) (f : S →ₗ[K] W) (keep : ∀ x : S, f x = 0 → (x : V) ∈ T) :
    finrank K S ≤ finrank K f.range + finrank K T := by
  let j : f.ker →ₗ[K] T := LinearMap.codRestrict T
    (S.subtype.comp f.ker.subtype) (fun x ↦ keep x.val (LinearMap.mem_ker.mp x.property))
  have hi : Function.Injective j := by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun u : T ↦ (u : V)) h))
  have d := LinearMap.finrank_le_finrank_of_injective hi
  exact f.finrank_range_add_finrank_ker.symm.le.trans (Nat.add_le_add_left d _)

/-- Tests with different target spaces bound the original dimension. The decreasing
sequence of survivors ends at zero. We do not need equality with each kernel. -/
theorem filtered_count {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {W : ℕ → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)]
    (P : ℕ → Submodule K V) (f : ∀ j, P j →ₗ[K] W j) (m : ℕ) (b : ℕ → ℕ)
    (start : P 0 = ⊤) (finish : P m = ⊥)
    (cost : ∀ j < m, finrank K (f j).range ≤ b j)
    (keep : ∀ j < m, ∀ x : P j, f j x = 0 → (x : V) ∈ P (j + 1)) :
    finrank K V ≤ ∑ j ∈ Finset.range m, b j := by
  have bound : ∀ t ≤ m, finrank K V ≤ (∑ j ∈ Finset.range t, b j) + finrank K (P t) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [congrArg (fun A : Submodule K V ↦ finrank K A) start]
      simp
    | succ t ih =>
      intro ht
      have tm := Nat.lt_of_succ_le ht
      rw [Finset.sum_range_succ]
      have step := rank_step (P t) (P (t + 1)) (f t) (keep t tm)
      have prev := ih tm.le
      have pay := cost t tm
      omega
  have last := bound m le_rfl
  rw [congrArg (fun A : Submodule K V ↦ finrank K A) finish] at last
  simpa using last

end RicciFlow.PointedCollapse
