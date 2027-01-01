/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic

/-! Absorbing finitely many initial covering numbers for proper metric spaces. -/
noncomputable section
open Set Filter Metric
namespace Metric

/-- Properness absorbs the finitely many indices preceding an eventual uniform
cover bound. The covering points remain in the actual closed source ball. -/
theorem exists_uniform_closedBall_cover_bound_of_eventually
    (X : ℕ → Type*) [∀ i, PseudoMetricSpace (X i)] [∀ i, ProperSpace (X i)]
    (o : ∀ i, X i) {R ε : ℝ} (hε : 0 < ε)
    (hcover : ∃ K : ℕ, ∀ᶠ i in atTop,
      ∃ s : Finset (closedBall (o i) R), s.card ≤ K ∧
        ∀ y : closedBall (o i) R, ∃ x ∈ s, dist y x < ε) :
    ∃ K : ℕ, ∀ i, ∃ s : Finset (closedBall (o i) R), s.card ≤ K ∧
      ∀ y : closedBall (o i) R, ∃ x ∈ s, dist y x < ε := by
  classical
  obtain ⟨K, hK⟩ := hcover
  obtain ⟨N, hN⟩ := eventually_atTop.mp hK
  have hlocal (i : ℕ) : ∃ s : Finset (closedBall (o i) R),
      ∀ y : closedBall (o i) R, ∃ x ∈ s, dist y x < ε := by
    obtain ⟨s, _, hs, hc⟩ := Metric.finite_approx_of_totallyBounded
      (isCompact_univ : IsCompact (univ : Set (closedBall (o i) R))).totallyBounded ε hε
    refine ⟨hs.toFinset, fun y => ?_⟩
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hc (mem_univ y))
    exact ⟨x, hs.mem_toFinset.mpr hx, hxy⟩
  choose s hs using hlocal
  let B := (Finset.range N).sum (fun i => (s i).card)
  refine ⟨K + B, fun i => ?_⟩
  by_cases hi : N ≤ i
  · obtain ⟨t, ht, htc⟩ := hN i hi
    exact ⟨t, ht.trans (Nat.le_add_right K B), htc⟩
  · have hiN : i ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hcard : (s i).card ≤ B :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (s j).card) hiN
    exact ⟨s i, hcard.trans (Nat.le_add_left B K), hs i⟩
end Metric
