/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ParabolicNeighborhoodLimitCover

/-! # Localized limit covers at a common terminal time

Bamler III, arXiv:2009.03243v2, `Lem_pass_covering_limit`, at the actual
metric-flow-pair interface. Sources have full ambient time domains and a
common terminal pole. Both outer and inner P-star neighborhoods retain ZERO
forward radius. The arbitrary prescribed sets and their original converging
point families are retained; source covering centers need not converge.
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

/-- An actual eventual upper-time bound permits a closed forward radius,
including zero, in the limit-to-source neighborhood comparison. -/
theorem eventually_mem_parabolicNeighborhood_of_pointConverges_of_eventually_time_le
    (hconv : MetricFlowPair.ConvergesWithinOnCompacts P C J)
    (hTimes : (P none).times.OrdConnected)
    (x y : ∀ o, (P o).flow.SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    (hy : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅)
    {A₀ A₁ m₀ m₁ p₀ p₁ : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁)
    (hbase₀ : ((x none).time : ℝ) - m₀ ∈ (P none).times)
    (hbase₁ : ((x none).time : ℝ) - m₁ ∈ (P none).times)
    (hsourceBase : ∀ᶠ n in atTop,
      ((x (some n)).time : ℝ) - m₁ ∈ (P (some n)).times)
    (hupper : ∀ᶠ n in atTop, ((y (some n)).time : ℝ) ≤ (x (some n)).time + p₁)
    (hmem : y none ∈ (P none).flow.parabolicNeighborhood (x none) A₀ m₀ p₀ hbase₀) :
    ∀ᶠ n in atTop,
      ∃ hb : ((x (some n)).time : ℝ) - m₁ ∈ (P (some n)).times,
        y (some n) ∈ (P (some n)).flow.parabolicNeighborhood (x (some n)) A₁ m₁ p₁ hb := by
  exact C.eventually_mem_parabolicNeighborhood_of_pointConverges_of_eventually_time_le
    (fun a b hab => (hconv a b (fun t ht => (P none).subset (hab ht))).1)
    hTimes x y hx hy hA hm hbase₀ hbase₁ hsourceBase hupper hmem

/-- Finite covers on the outer original-source neighborhoods give a cover of
an arbitrary prescribed limit set inside the inner terminal neighborhood.
All target covering centers lie in that set AND in the inner neighborhood.
The same cardinal bound is retained, with source radius r/8 and target radius r. -/
theorem exists_finset_localized_parabolicNeighborhood_cover_of_convergent_source_covers
    (hconv : MetricFlowPair.ConvergesWithinOnCompacts P C J)
    (hTimes : (P none).times.OrdConnected)
    (hfull : ∀ n, I (some n) ⊆ (P (some n)).times)
    (x : ∀ o, (P o).flow.SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    (hfixed : ∀ n, ((x (some n)).time : ℝ) = (x none).time)
    (htop : ∀ n, IsGreatest (P (some n)).times ((x (some n)).time : ℝ))
    {A₀ A₁ m₀ m₁ r : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hr : 0 < r)
    (hbase₀ : ((x none).time : ℝ) - m₀ ∈ (P none).times)
    (hbase₁ : ((x none).time : ℝ) - m₁ ∈ (P none).times)
    (hdeep : ((x none).time : ℝ) - m₀ - (r ^ 2 : ℝ≥0) ∈ (P none).times)
    (S : ∀ o, Set (P o).flow.SpaceTime) (N : ℕ)
    (happrox : ∀ z ∈ S none, ∃ y : ∀ o, (P o).flow.SpaceTime,
      y none = z ∧ C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ ∧
        ∀ᶠ n in atTop, y (some n) ∈ S (some n))
    (hcover : ∀ᶠ n in atTop, ∃ c : Finset (P (some n)).flow.SpaceTime,
      c.card ≤ N ∧ ∀ z ∈ S (some n),
        ∀ hb : ((x (some n)).time : ℝ) - m₁ ∈ (P (some n)).times,
          z ∈ (P (some n)).flow.parabolicNeighborhood (x (some n)) A₁ m₁ 0 hb →
            ∃ p ∈ c, ∃ hp : (p.time : ℝ) - ((r / 8) ^ 2 : ℝ≥0) ∈ (P (some n)).times,
              z ∈ (P (some n)).flow.parabolicNeighborhood p (r / 8)
                ((r / 8) ^ 2) ((r / 8) ^ 2) hp) :
    ∃ c : Finset (P none).flow.SpaceTime,
      (c : Set _) ⊆ S none ∩ (P none).flow.parabolicNeighborhood (x none) A₀ m₀ 0 hbase₀ ∧
      c.card ≤ N ∧ ∀ z ∈ S none ∩
        (P none).flow.parabolicNeighborhood (x none) A₀ m₀ 0 hbase₀,
        ∃ p ∈ c, ∃ hp : (p.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ (P none).times,
          z ∈ (P none).flow.parabolicNeighborhood p r (r ^ 2) (r ^ 2) hp := by
  exact C.exists_finset_localized_parabolicNeighborhood_cover_of_convergent_source_covers
    (fun a b hab => (hconv a b (fun t ht => (P none).subset (hab ht))).1) hTimes
    (fun a b hab => ((hconv a b (fun t ht => (P none).subset (hab ht))).2.1).mono
      (fun n hn t ht => hfull n (hn.1 ht))) x hx hfixed htop
    hA hm hr hbase₀ hbase₁ hdeep S N happrox hcover

end RicciFlow.Bamler.Structure
