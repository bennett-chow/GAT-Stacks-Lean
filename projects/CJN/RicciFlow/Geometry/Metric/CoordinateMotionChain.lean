/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite coordinate-motion chains with total travel and transverse invariant control. -/

noncomputable section
namespace RicciFlow.Geometry
open Set WithLp
/-- The actual successive returned coordinate motions. -/
def coordinateMotionChain {M : Type*} {G : Set M} {k : ℕ}
    (P : Fin k → ℝ → G → G) (j : ℕ → Fin k) (t : ℕ → ℝ) (x : G) : ℕ → G
  | 0 => x
  | n + 1 => P (j n) (t n) (coordinateMotionChain P j t x n)

/-- A total travel budget keeps every intermediate coordinate motion in
its valid domain and bounds its total metric displacement. -/
theorem coordinateMotionChain_travel_control
    {M : Type*} [MetricSpace M] {G : Set M} {k : ℕ}
    (P : Fin k → ℝ → G → G) (o : M)
    {R T L d : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hmove : ∀ j t (x : G), x.val ∈ Metric.ball o R → |t| ≤ T →
      dist x.val (P j t x).val ≤ L * |t| + d)
    (N : ℕ) (j : ℕ → Fin k) (t : ℕ → ℝ) (x : G)
    (ht : ∀ i < N, |t i| ≤ T)
    (hbudget : dist o x.val + ∑ i ∈ Finset.range N, (L * |t i| + d) < R) :
    (∀ n ≤ N, (coordinateMotionChain P j t x n).val ∈ Metric.ball o R) ∧
    dist x.val (coordinateMotionChain P j t x N).val ≤
      ∑ i ∈ Finset.range N, (L * |t i| + d) := by
  let X := coordinateMotionChain P j t x
  have hcost i : 0 ≤ L * |t i| + d := by positivity
  have hsum n (hn : n ≤ N) :
      (∑ i ∈ Finset.range n, (L * |t i| + d)) ≤
        ∑ i ∈ Finset.range N, (L * |t i| + d) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun i _ _ => hcost i)
  have hdist n (hn : n ≤ N) : dist x.val (X n).val ≤
      ∑ i ∈ Finset.range n, (L * |t i| + d) := by
    induction n with
    | zero => simp [X, coordinateMotionChain]
    | succ n ih =>
      have hnN : n < N := hn
      have hi := ih hnN.le
      have hinner : (X n).val ∈ Metric.ball o R := by
        have hh := dist_triangle o x.val (X n).val
        rw [Metric.mem_ball, dist_comm]
        linarith only [hh, hi, hsum n hnN.le, hbudget]
      have hm := hmove (j n) (t n) (X n) hinner (ht n hnN)
      have htri := dist_triangle x.val (X n).val (X (n + 1)).val
      change dist x.val (P (j n) (t n) (X n)).val ≤ _
      rw [Finset.sum_range_succ]
      change dist x.val (X (n + 1)).val ≤ _
      exact htri.trans (add_le_add hi hm)
  have hinner n (hn : n ≤ N) : (X n).val ∈ Metric.ball o R := by
    have hh := dist_triangle o x.val (X n).val
    rw [Metric.mem_ball, dist_comm]
    linarith only [hh, hdist n hn, hsum n hn, hbudget]
  exact ⟨hinner, hdist N le_rfl⟩

/-- A total travel budget keeps every intermediate coordinate motion in
its valid domain. The resulting tuple error is the sum of actual errors. -/
theorem coordinateMotionChain_control
    {M : Type*} [MetricSpace M] {G : Set M} {k : ℕ}
    (P : Fin k → ℝ → G → G) (u : M → EuclideanSpace ℝ (Fin k)) (o : M)
    {R T L d ε : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hmove : ∀ j t (x : G), x.val ∈ Metric.ball o R → |t| ≤ T →
      dist x.val (P j t x).val ≤ L * |t| + d)
    (hcoord : ∀ j t (x : G), x.val ∈ Metric.ball o R → |t| ≤ T →
      ‖u (P j t x).val - u x.val - t • PiLp.single 2 j 1‖ ≤ ε)
    (N : ℕ) (j : ℕ → Fin k) (t : ℕ → ℝ) (x : G)
    (ht : ∀ i < N, |t i| ≤ T)
    (hbudget : dist o x.val + ∑ i ∈ Finset.range N, (L * |t i| + d) < R) :
    (∀ n ≤ N, (coordinateMotionChain P j t x n).val ∈ Metric.ball o R) ∧
    dist x.val (coordinateMotionChain P j t x N).val ≤
      ∑ i ∈ Finset.range N, (L * |t i| + d) ∧
    ‖u (coordinateMotionChain P j t x N).val - u x.val -
      ∑ i ∈ Finset.range N, t i • PiLp.single 2 (j i) 1‖ ≤ (N : ℝ) * ε := by
  let X := coordinateMotionChain P j t x
  obtain ⟨hinner, hdist⟩ := coordinateMotionChain_travel_control
    P o hL hd hmove N j t x ht hbudget
  refine ⟨hinner, hdist, ?_⟩
  have herror n (hn : n ≤ N) :
      ‖u (X n).val - u x.val - ∑ i ∈ Finset.range n, t i • PiLp.single 2 (j i) 1‖ ≤
        (n : ℝ) * ε := by
    induction n with
    | zero => simp [X, coordinateMotionChain]
    | succ n ih =>
      have hnN : n < N := hn
      have hi := ih hnN.le
      have he := hcoord (j n) (t n) (X n) (hinner n hnN.le) (ht n hnN)
      rw [Finset.sum_range_succ]
      have hv : u (X (n + 1)).val - u x.val -
          ((∑ i ∈ Finset.range n, t i • PiLp.single 2 (j i) 1) + t n • PiLp.single 2 (j n) 1) =
          (u (X n).val - u x.val - ∑ i ∈ Finset.range n, t i • PiLp.single 2 (j i) 1) +
            (u (X (n + 1)).val - u (X n).val - t n • PiLp.single 2 (j n) 1) := by abel
      rw [hv]
      change ‖u (X (n + 1)).val - u (X n).val - t n • PiLp.single 2 (j n) 1‖ ≤ ε at he
      calc
        _ ≤ (n : ℝ) * ε + ε := (norm_add_le _ _).trans (add_le_add hi he)
        _ = _ := by push_cast; ring
  exact herror N le_rfl

/-- On two independently timed chains, one common per-step transverse
invariant bound accumulates linearly, with the same returned point maps. -/
theorem coordinateMotionChain_quadratic_control
    {M : Type*} [MetricSpace M] {G : Set M} {k : ℕ}
    (P : Fin k → ℝ → G → G) (u : M → EuclideanSpace ℝ (Fin k)) (o : M)
    {R T L d K : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hmove : ∀ j t (x : G), x.val ∈ Metric.ball o R → |t| ≤ T →
      dist x.val (P j t x).val ≤ L * |t| + d)
    (hQ : ∀ j t s (x y : G), x.val ∈ Metric.ball o R → y.val ∈ Metric.ball o R →
      |t| ≤ T → |s| ≤ T →
      |(dist (P j t x).val (P j s y).val ^ 2 - ‖u (P j t x).val - u (P j s y).val‖ ^ 2) -
        (dist x.val y.val ^ 2 - ‖u x.val - u y.val‖ ^ 2)| ≤ K)
    (N : ℕ) (j : ℕ → Fin k) (t s : ℕ → ℝ) (x y : G)
    (ht : ∀ i < N, |t i| ≤ T) (hs : ∀ i < N, |s i| ≤ T)
    (hbx : dist o x.val + ∑ i ∈ Finset.range N, (L * |t i| + d) < R)
    (hby : dist o y.val + ∑ i ∈ Finset.range N, (L * |s i| + d) < R) :
    let X := coordinateMotionChain P j t x
    let Y := coordinateMotionChain P j s y
    |(dist (X N).val (Y N).val ^ 2 - ‖u (X N).val - u (Y N).val‖ ^ 2) -
      (dist x.val y.val ^ 2 - ‖u x.val - u y.val‖ ^ 2)| ≤ (N : ℝ) * K := by
  let X := coordinateMotionChain P j t x
  let Y := coordinateMotionChain P j s y
  have hx := (coordinateMotionChain_travel_control P o hL hd hmove N j t x ht hbx).1
  have hy := (coordinateMotionChain_travel_control P o hL hd hmove N j s y hs hby).1
  let F := fun n => dist (X n).val (Y n).val ^ 2 - ‖u (X n).val - u (Y n).val‖ ^ 2
  have hh := dist_le_range_sum_of_dist_le (f := F) N (d := fun _ => K) (by
    intro i hi
    rw [dist_comm, Real.dist_eq]
    exact hQ (j i) (t i) (s i) (X i) (Y i) (hx i hi.le) (hy i hi.le) (ht i hi) (hs i hi))
  simpa only [F, X, Y, coordinateMotionChain, Real.dist_eq, abs_sub_comm,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hh
end RicciFlow.Geometry
