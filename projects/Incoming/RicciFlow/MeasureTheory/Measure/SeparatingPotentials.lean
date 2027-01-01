/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Moving the strict crossing between a compact set and an open set -/

open Set Filter
open scoped Topology

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X]

/-- Differences of admissible potentials separate compact sets from
the complement of an open neighborhood with a uniform gap. -/
def HasSeparatingPotentials (P : Set (X → ℝ)) : Prop :=
  ∀ K G : Set X, IsCompact K → IsOpen G → K ⊆ G →
    ∃ a ∈ P, ∃ b ∈ P, ∃ r : ℝ, 0 < r ∧ (∀ x ∈ K, b x + r ≤ a x) ∧
      ∀ x ∉ G, a x + r ≤ b x

/-- A sufficiently small positive mixing weight loses less than a
prescribed positive amount in the comparison of two masses. -/
theorem exists_mixing_weight {M A B : ℝ} (gap : B < A) (d : ℕ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ M < (1 - t) ^ d * (A + (M - B)) := by
  have h : Continuous (fun t : ℝ => (1 - t) ^ d * (A + (M - B))) :=
    ((continuous_const.sub continuous_id).pow d).mul continuous_const
  have h₀ : M < (1 - (0 : ℝ)) ^ d * (A + (M - B)) := by
    rw [sub_zero, one_pow, one_mul]
    linarith
  have gt := h.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
  have close : ∀ᶠ t in 𝓝[>] (0 : ℝ), M < (1 - t) ^ d * (A + (M - B)) :=
    gt.eventually (lt_mem_nhds h₀)
  exact ((eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one))).and close).exists.imp
    fun _ h => ⟨h.1.1, h.1.2, h.2⟩

omit [TopologicalSpace X] in
/-- Choose the comparison weight first, then use uniform convergence
to force strict crossing on the compact set and the reverse inequality
outside the open neighborhood. -/
theorem eventually_mixed_crossing {K G : Set X} {u a b : X → ℝ} {v : ℕ → X → ℝ}
    (hv : TendstoUniformly v u atTop) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (one : t < 1)
    (hi : ∀ x ∈ K, b x + r ≤ a x) (ho : ∀ x ∉ G, a x + r ≤ b x) :
    ∀ᶠ n in atTop,
      (∀ x ∈ K, (1 - t) * v n x + t * b x < (1 - t) * u x + t * a x) ∧
      (∀ x ∉ G, (1 - t) * u x + t * a x ≤ (1 - t) * v n x + t * b x) := by
  filter_upwards [Metric.tendstoUniformly_iff.mp hv (t * r) (mul_pos ht hr)] with n hn
  have gap (x : X) : (1 - t) * |u x - v n x| < t * r := by
    have e := hn x
    rw [Real.dist_eq] at e
    nlinarith [mul_nonneg ht.le (abs_nonneg (u x - v n x))]
  constructor
  · intro x hx
    have low := mul_le_mul_of_nonneg_left (neg_le_abs (u x - v n x)) (sub_nonneg.mpr one.le)
    linarith [gap x, mul_le_mul_of_nonneg_left (hi x hx) ht.le]
  · intro x hx
    have up := mul_le_mul_of_nonneg_left (le_abs_self (u x - v n x)) (sub_nonneg.mpr one.le)
    linarith [gap x, mul_le_mul_of_nonneg_left (ho x hx) ht.le]

end MeasureTheory
