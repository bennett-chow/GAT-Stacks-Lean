/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Curvature blow-up points escape compact sets and admit separated subsequences

The function is arbitrary and continuous. The CFSZ consumer uses the actual curvature norm.
-/

open Filter
open scoped Topology

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- Divergent continuous values force distances to infinity in a proper space. -/
theorem tendsto_dist_atTop_of_continuous_values [ProperSpace X] {f : X → ℝ}
    (hf : Continuous f) {x : ℕ → X} (hx : Tendsto (fun i => f (x i)) atTop atTop)
    (o : X) : Tendsto (fun i => dist (x i) o) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro R
  obtain ⟨C, hC⟩ := (isCompact_closedBall o R).bddAbove_image hf.continuousOn
  filter_upwards [hx.eventually (eventually_gt_atTop C)] with i hi
  by_contra h
  have hmem : x i ∈ closedBall o R := mem_closedBall.mpr (le_of_lt (lt_of_not_ge h))
  have hle : f (x i) ≤ C := hC (Set.mem_image_of_mem f hmem)
  exact (not_lt_of_ge hle) hi

/-- An escaping sequence admits a subsequence separated by any fixed radius. -/
theorem exists_separated_subsequence {x : ℕ → X} {o : X}
    (hx : Tendsto (fun i => dist (x i) o) atTop atTop) {R : ℝ} (hR : 0 ≤ R) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      Pairwise (fun i j => R < dist (x (phi i)) (x (phi j))) := by
  have hn : ∀ n : ℕ, ∃ k : ℕ, n < k ∧ dist (x n) o + R < dist (x k) o := by
    intro n
    exact ((eventually_gt_atTop n).and
      (hx.eventually (eventually_gt_atTop (dist (x n) o + R)))).exists
  choose next hnext using hn
  let phi : ℕ → ℕ := fun n => (next^[n]) 0
  have hstep (n : ℕ) : phi (n + 1) = next (phi n) := by
    exact Function.iterate_succ_apply' next n 0
  have hphi : StrictMono phi := strictMono_nat_of_lt_succ fun n => by
    rw [hstep]
    exact (hnext (phi n)).1
  have hgap (n : ℕ) : dist (x (phi n)) o + R < dist (x (phi (n + 1))) o := by
    rw [hstep]
    exact (hnext (phi n)).2
  have hrad : StrictMono (fun n => dist (x (phi n)) o) :=
    strictMono_nat_of_lt_succ fun n => lt_of_le_of_lt (le_add_of_nonneg_right hR) (hgap n)
  have hsep {i j : ℕ} (hij : i < j) : R < dist (x (phi i)) (x (phi j)) := by
    have hg := (hgap i).trans_le (hrad.monotone (Nat.succ_le_of_lt hij))
    have ht := dist_triangle (x (phi j)) (x (phi i)) o
    rw [dist_comm (x (phi j)) (x (phi i))] at ht
    linarith
  refine ⟨phi, hphi, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hsep h
  · simpa only [dist_comm] using hsep h

end Metric
