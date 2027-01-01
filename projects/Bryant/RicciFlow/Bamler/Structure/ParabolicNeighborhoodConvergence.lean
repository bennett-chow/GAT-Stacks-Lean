/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointConvergenceNeighborhood
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact

/-! # Pair-convergence corollaries for actual P-star neighborhoods

Bamler III, arXiv:2009.03243v2, `Lem_conv_P_star` (a), (b).
Pair convergence supplies conull correspondence windows to the general
point-convergence theorems. These accepted pair-level contracts are unchanged;
the primary metric-flow theorems also cover original terminal source points.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped ENNReal NNReal Topology
universe u v
namespace RicciFlow.Bamler.Structure

variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Frequent membership in the smaller actual source P-star neighborhoods implies
membership of the limit in the enlarged limit neighborhood. The spatial and
backward radii have strict slack; the forward radius may be unchanged. All
kernels, slice metrics, and embeddings belong to the original P and C. -/
theorem mem_parabolicNeighborhood_of_pointConverges_of_frequently_mem
    (hconv : MetricFlowPair.ConvergesWithinOnCompacts P C J)
    (hTimes : (P none).times.OrdConnected)
    (x y : ∀ o, (P o).flow.SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    (hy : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅)
    {A₀ A₁ m₀ m₁ p₀ p₁ : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hp : p₀ ≤ p₁)
    (hbase : ((x none).time : ℝ) - m₁ ∈ (P none).times)
    (hmem : ∃ᶠ n in atTop,
      ∃ hb : ((x (some n)).time : ℝ) - m₀ ∈ (P (some n)).times,
        y (some n) ∈ (P (some n)).flow.parabolicNeighborhood (x (some n)) A₀ m₀ p₀ hb) :
    y none ∈ (P none).flow.parabolicNeighborhood (x none) A₁ m₁ p₁ hbase := by
  exact C.mem_parabolicNeighborhood_of_pointConverges_of_frequently_mem
    (fun a b hab => (hconv a b (fun t ht => (P none).subset (hab ht))).1)
    hTimes x y hx hy hA hm hp hbase hmem

/-- Limit membership in the smaller P-star neighborhood implies eventual source
membership in the enlarged one, whenever the latter base times exist eventually.
This is the literal neighborhood-existence qualification of the source lemma.
The moving source base times are retained; they are never identified with the
fixed limit comparison time. -/
theorem eventually_mem_parabolicNeighborhood_of_pointConverges
    (hconv : MetricFlowPair.ConvergesWithinOnCompacts P C J)
    (hTimes : (P none).times.OrdConnected)
    (x y : ∀ o, (P o).flow.SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    (hy : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅)
    {A₀ A₁ m₀ m₁ p₀ p₁ : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hp : p₀ < p₁)
    (hbase₀ : ((x none).time : ℝ) - m₀ ∈ (P none).times)
    (hbase₁ : ((x none).time : ℝ) - m₁ ∈ (P none).times)
    (hsourceBase : ∀ᶠ n in atTop,
      ((x (some n)).time : ℝ) - m₁ ∈ (P (some n)).times)
    (hmem : y none ∈ (P none).flow.parabolicNeighborhood (x none) A₀ m₀ p₀ hbase₀) :
    ∀ᶠ n in atTop,
      ∃ hb : ((x (some n)).time : ℝ) - m₁ ∈ (P (some n)).times,
        y (some n) ∈ (P (some n)).flow.parabolicNeighborhood (x (some n)) A₁ m₁ p₁ hb := by
  exact C.eventually_mem_parabolicNeighborhood_of_pointConverges
    (fun a b hab => (hconv a b (fun t ht => (P none).subset (hab ht))).1)
    hTimes x y hx hy hA hm hp hbase₀ hbase₁ hsourceBase hmem

end RicciFlow.Bamler.Structure
