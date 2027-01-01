/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Escape from compact sets and separated subsequences

A continuous real function diverging along a family forces the family to leave
every compact set. For sequences in a proper pseudometric space this yields a
subsequence separated by any prescribed distance, and hence pairwise disjoint
closed balls of any fixed radius. These are the compact-escape ingredients in
placing many disjoint copies of a CFSZ blowup core.
-/

open Filter Set

/-- Divergence of a continuous real-valued function forces its arguments to escape
all compact sets. No properness or local compactness of the source is needed. -/
theorem Continuous.tendsto_cocompact_of_comp_tendsto_atTop
    {X A : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {x : A → X} {l : Filter A} (h : Tendsto (fun a => f (x a)) l atTop) :
    Tendsto x l (cocompact X) := by
  apply Filter.hasBasis_cocompact.tendsto_right_iff.mpr
  intro K hK
  obtain ⟨M, hM⟩ := hK.bddAbove_image hf.continuousOn
  filter_upwards [h.eventually (eventually_gt_atTop M)] with a ha
  exact fun hx => (not_le_of_gt ha) (hM ⟨x a, hx, rfl⟩)

namespace Metric
variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X]

/-- A sequence escaping compact sets has a subsequence separated by any fixed distance. -/
theorem exists_strictMono_pairwise_dist_gt_of_tendsto_cocompact {x : ℕ → X}
    (hx : Tendsto x atTop (cocompact X)) (R : ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Pairwise (fun i j => R < dist (x (φ i)) (x (φ j))) := by
  classical
  have hfar (n : ℕ) : ∃ m, n < m ∧ ∀ k ≤ n, R < dist (x m) (x k) := by
    have he : ∀ᶠ m in atTop, ∀ k : Fin (n + 1), R < dist (x m) (x k) := by
      apply eventually_all.mpr
      intro k
      exact ((tendsto_dist_right_cocompact_atTop (x k)).comp hx).eventually
        (eventually_gt_atTop R)
    obtain ⟨m, hm, hd⟩ := ((eventually_gt_atTop n).and he).exists
    exact ⟨m, hm, fun k hk => hd ⟨k, Nat.lt_succ_of_le hk⟩⟩
  choose F hF hdist using hfar
  let φ : ℕ → ℕ := fun n => F^[n] 0
  have hsucc (n : ℕ) : φ (n + 1) = F (φ n) := Function.iterate_succ_apply' _ _ _
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n => by
    rw [hsucc]
    exact hF _
  have hsep {i j : ℕ} (hij : i < j) : R < dist (x (φ i)) (x (φ j)) := by
    cases j with
    | zero => exact (Nat.not_lt_zero _ hij).elim
    | succ j =>
      rw [hsucc, dist_comm]
      exact hdist (φ j) (φ i) (hφ.monotone (Nat.le_of_lt_succ hij))
  refine ⟨φ, hφ, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact hsep h
  · simpa only [dist_comm] using hsep h

/-- Fixed-radius closed balls along a subsequence of escaping centers are pairwise disjoint. -/
theorem exists_strictMono_pairwise_disjoint_closedBall_of_tendsto_cocompact {x : ℕ → X}
    (hx : Tendsto x atTop (cocompact X)) (r : ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Pairwise (fun i j => Disjoint (closedBall (x (φ i)) r) (closedBall (x (φ j)) r)) := by
  obtain ⟨φ, hφ, hsep⟩ := exists_strictMono_pairwise_dist_gt_of_tendsto_cocompact hx (r + r)
  exact ⟨φ, hφ, fun i j hij => closedBall_disjoint_closedBall (hsep hij)⟩
end Metric
