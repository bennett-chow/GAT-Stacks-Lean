/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointConvergenceCover
import RicciFlow.Bamler.Structure.ParabolicNeighborhoodConvergence
import RicciFlow.Bamler.MetricFlow.MovingTimeAdmission

/-! # Pair-convergence corollary for finite P-star covers

The unchanged pair-level contract is a specialization of the general full-flow
covering theorem. Pair convergence and full source times supply actual compact-
interval admission. Original source/target sets and all covering radii remain.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open Bamler Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Topology NNReal
namespace RicciFlow.Bamler.Structure
universe u v
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Uniform finite source covers at radius r/8 give a limit cover at radius r,
with the same cardinal bound and centers in the prescribed limit set. Source
time admission for recentering is derived from convergence and full source times.
No retained-time membership or convergent covering centers are assumed. -/
theorem exists_finset_parabolicNeighborhood_cover_of_convergent_source_covers
    (hconv : MetricFlowPair.ConvergesWithinOnCompacts P C J)
    (hTimes : (P none).times.OrdConnected)
    (hfull : ∀ n, I (some n) ⊆ (P (some n)).times)
    (S : ∀ o, Set (P o).flow.SpaceTime) (N : ℕ) {r : ℝ≥0} (hr : 0 < r)
    (hbase : ∀ z ∈ S none, (z.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ (P none).times)
    (happrox : ∀ z ∈ S none, ∃ x : ∀ o, (P o).flow.SpaceTime,
      x none = z ∧ C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅ ∧
        ∀ᶠ n in atTop, x (some n) ∈ S (some n))
    (hcover : ∀ᶠ n in atTop, ∃ c : Finset (P (some n)).flow.SpaceTime,
      c.card ≤ N ∧ ∀ z ∈ S (some n), ∃ p ∈ c,
        ∃ hb : (p.time : ℝ) - ((r / 8) ^ 2 : ℝ≥0) ∈ (P (some n)).times,
          z ∈ (P (some n)).flow.parabolicNeighborhood p (r / 8)
            ((r / 8) ^ 2) ((r / 8) ^ 2) hb) :
    ∃ c : Finset (P none).flow.SpaceTime, (c : Set _) ⊆ S none ∧ c.card ≤ N ∧
      ∀ z ∈ S none, ∃ p ∈ c,
        ∃ hb : (p.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ (P none).times,
          z ∈ (P none).flow.parabolicNeighborhood p r (r ^ 2) (r ^ 2) hb := by
  exact C.exists_finset_parabolicNeighborhood_cover_of_convergent_source_covers
    (fun a b hab => (hconv a b (fun t ht => (P none).subset (hab ht))).1) hTimes
    (fun a b hab => ((hconv a b (fun t ht => (P none).subset (hab ht))).2.1).mono
      (fun n hn t ht => hfull n (hn.1 ht))) S N hr hbase happrox hcover

end RicciFlow.Bamler.Structure
