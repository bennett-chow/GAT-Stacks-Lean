/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted audit of the metric consequences of two marked limits.
-/
import RicciFlow.Topology.MetricSpace.Bounded
import RicciFlow.Topology.MetricSpace.GromovHausdorff
import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic.Linarith

open Filter Metric GromovHausdorff
open scoped Topology

namespace MMPCheck

variable {Y : Type*} [MetricSpace Y] [Nonempty Y] [CompactSpace Y]
    {Z : ℝ → Type*} [∀ t, MetricSpace (Z t)] [∀ t, CompactSpace (Z t)] [∀ t, Nonempty (Z t)]

/-- The exact distortion of the graph. -/
noncomputable def graphError (π : ∀ t, Z t → Y) (t : ℝ) : ℝ :=
  ⨆ p : Z t × Z t, |dist p.1 p.2 - dist (π t p.1) (π t p.2)|

/-- The comparison is simultaneous over all completed points. -/
def markedAt (π : ∀ t, Z t → Y) (l : Filter ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, ∀ x y : Z t, |dist x y - dist (π t x) (π t y)| < ε

/-- The slice type can vary with time. Its arbitrary value at zero is unused. -/
theorem two_sided_check (π : ∀ t, Z t → Y)
    (onto : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Function.Surjective (π t))
    (incoming : markedAt π (𝓝[<] 0)) (outgoing : markedAt π (𝓝[>] 0)) :
    markedAt π (𝓝[≠] 0) ∧
    Tendsto (graphError π) (𝓝[≠] 0) (𝓝 0) ∧
    (∀ᶠ t in 𝓝[≠] (0 : ℝ), ghDist (Z t) Y ≤ graphError π t / 2 ∧
      ∀ y, diam ((π t) ⁻¹' {y}) ≤ graphError π t) ∧
    Tendsto (fun t => ghDist (Z t) Y) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun t => ⨆ y, diam ((π t) ⁻¹' {y})) (𝓝[≠] 0) (𝓝 0) := by
  have both : markedAt π (𝓝[≠] 0) := by
    intro ε hε
    rw [← nhdsLT_sup_nhdsGT, eventually_sup]
    exact ⟨incoming ε hε, outgoing ε hε⟩
  have bound (t : ℝ) (x y : Z t) :
      |dist x y - dist (π t x) (π t y)| ≤ graphError π t := by
    apply le_ciSup (f := fun p : Z t × Z t =>
      |dist p.1 p.2 - dist (π t p.1) (π t p.2)|) _ (x, y)
    refine ⟨diam (Set.univ : Set (Z t)) + diam (Set.univ : Set Y), ?_⟩
    rintro _ ⟨⟨u,v⟩,rfl⟩
    change |dist u v - dist (π t u) (π t v)| ≤ _
    have h₁ := dist_le_diam_of_mem (isCompact_univ.isBounded) (Set.mem_univ u) (Set.mem_univ v)
    have h₂ := dist_le_diam_of_mem (isCompact_univ.isBounded)
      (Set.mem_univ (π t u)) (Set.mem_univ (π t v))
    exact abs_le.mpr ⟨by linarith [dist_nonneg (x := u) (y := v)],
      by linarith [dist_nonneg (x := π t u) (y := π t v)]⟩
  have pos (t : ℝ) : 0 ≤ graphError π t := by
    obtain ⟨z⟩ := ‹∀ t, Nonempty (Z t)› t
    exact le_trans (abs_nonneg _) (bound t z z)
  have small : Tendsto (graphError π) (𝓝[≠] 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [both (ε / 2) (half_pos hε)] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pos t)]
    exact lt_of_le_of_lt (ciSup_le fun p : Z t × Z t => (ht p.1 p.2).le) (half_lt_self hε)
  have fiber (t : ℝ) (y : Y) : diam ((π t) ⁻¹' {y}) ≤ graphError π t :=
    diam_fiber_le_of_dist_le_add (pos t)
      (fun x z => sub_le_iff_le_add'.mp (abs_le.mp (bound t x z)).2) y
  have graph : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ghDist (Z t) Y ≤ graphError π t / 2 :=
    onto.mono fun t h => ghDist_le_of_surjective_distortion h (bound t)
  refine ⟨both, small, graph.mono fun t h => ⟨h, fiber t⟩, ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [graph, tendsto_nhds.mp small ε hε] with t h ht
    have hp : 0 ≤ ghDist (Z t) Y := by
      obtain ⟨_, _, _, _, he⟩ := ghDist_eq_hausdorffDist (Z t) Y
      rw [he]
      exact hausdorffDist_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pos t)] at ht
    linarith
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [tendsto_nhds.mp small ε hε] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pos t)] at ht
    have hp : 0 ≤ ⨆ y, diam ((π t) ⁻¹' {y}) := by
      obtain ⟨y⟩ := ‹Nonempty Y›
      exact diam_nonneg.trans (le_ciSup (f := fun y => diam ((π t) ⁻¹' {y}))
        (show BddAbove _ from ⟨graphError π t, Set.forall_mem_range.mpr (fiber t)⟩) y)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]
    exact lt_of_le_of_lt (ciSup_le (fiber t)) ht

end MMPCheck

