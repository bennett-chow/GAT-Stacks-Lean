/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# Finite packing from lower bounds for ball masses

A probability has only finitely many disjoint balls of a fixed positive mass.
Maximizing the cardinality of a separated set gives a finite cover of all
points with that mass lower bound. The centers may be restricted to a given
set, for example the measure's support. No compactness or properness is assumed.
-/

open Set Metric
open scoped ENNReal

namespace MeasureTheory
/-- Disjoint closed balls with mass at least `b` have total lower mass at most one. -/
theorem card_mul_le_one_of_disjoint_mass_balls
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (s : Finset X) {r b : ℝ}
    (hm : ∀ x ∈ s, ENNReal.ofReal b ≤ μ (closedBall x r))
    (hd : (s : Set X).PairwiseDisjoint (fun x => closedBall x r)) :
    (s.card : ℝ) * b ≤ 1 := by
  have h : ENNReal.ofReal ((s.card : ℝ) * b) ≤ 1 := by
    calc
      _ = ∑ x ∈ s, ENNReal.ofReal b := by simp [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ∑ x ∈ s, μ (closedBall x r) := Finset.sum_le_sum hm
      _ = μ (⋃ x ∈ s, closedBall x r) :=
        (measure_biUnion_finset hd (fun _ _ => isClosed_closedBall.measurableSet)).symm
      _ ≤ 1 := by simpa using measure_mono (μ := μ) (Set.subset_univ (⋃ x ∈ s, closedBall x r))
  exact (ENNReal.ofReal_le_one).mp h
end MeasureTheory
namespace MeasureTheory
/-- Points in a prescribed set with radius-`r` closed-ball mass at least `b > 0`
are covered by radius-`2*r` closed balls about at most `1/b` such points. -/
theorem exists_finite_mass_ball_cover_on
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A : Set X) {r b : ℝ} (hr : 0 ≤ r) (hb : 0 < b) :
    ∃ s : Finset X, (s : Set X) ⊆ A ∧ (s.card : ℝ) * b ≤ 1 ∧
      (∀ y ∈ s, ENNReal.ofReal b ≤ μ (closedBall y r)) ∧
      ∀ x ∈ A, ENNReal.ofReal b ≤ μ (closedBall x r) →
        ∃ y ∈ s, dist x y ≤ 2 * r := by
  classical
  let P (s : Finset X) : Prop :=
    ((s : Set X) ⊆ A) ∧ (∀ y ∈ s, ENNReal.ofReal b ≤ μ (closedBall y r)) ∧
    (s : Set X).Pairwise (fun x y => 2 * r < dist x y)
  have hdisj {s : Finset X} (hs : P s) :
      (s : Set X).PairwiseDisjoint (fun x => closedBall x r) := by
    intro x hx y hy hxy
    exact closedBall_disjoint_closedBall (by linarith [hs.2.2 hx hy hxy])
  have hbound {s : Finset X} (hs : P s) : (s.card : ℝ) ≤ 1 / b := by
    apply (le_div_iff₀ hb).mpr
    exact card_mul_le_one_of_disjoint_mass_balls μ s hs.2.1 (hdisj hs)
  let S : Set ℕ := {n | ∃ s : Finset X, P s ∧ s.card = n}
  have hS : BddAbove S := by
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / b)
    refine ⟨N, ?_⟩
    rintro n ⟨s, hs, rfl⟩
    exact_mod_cast (hbound hs).trans hN
  have hne : S.Nonempty := ⟨0, ∅, by simp [P], by simp⟩
  obtain ⟨n, ⟨s, hs, rfl⟩, hmax⟩ := hS.exists_isGreatest_of_nonempty hne
  refine ⟨s, hs.1, card_mul_le_one_of_disjoint_mass_balls μ s hs.2.1 (hdisj hs), hs.2.1, ?_⟩
  intro x hxA hx
  by_contra h
  push Not at h
  have hxs : x ∉ s := by
    intro hx'
    have hxx := h x hx'
    simp only [dist_self] at hxx
    linarith
  have hins : P (insert x s) := by
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hxA
      · exact hs.1 hy
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact hs.2.1 y hy
    · intro y hy z hz hyz
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hy hz
      rcases hy with rfl | hy
      · exact h z (by simpa using hz.resolve_left (Ne.symm hyz))
      · rcases hz with rfl | hz
        · simpa only [dist_comm] using h y hy
        · exact hs.2.2 hy hz hyz
  have hc := hmax (show (insert x s).card ∈ S from ⟨insert x s, hins, rfl⟩)
  rw [Finset.card_insert_of_notMem hxs] at hc
  omega
end MeasureTheory
namespace MeasureTheory
/-- All points with a prescribed ball-mass lower bound have a finite cover. -/
theorem exists_finite_mass_ball_cover
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {r b : ℝ} (hr : 0 ≤ r) (hb : 0 < b) :
    ∃ s : Finset X, (s.card : ℝ) * b ≤ 1 ∧
      (∀ y ∈ s, ENNReal.ofReal b ≤ μ (closedBall y r)) ∧
      ∀ x, ENNReal.ofReal b ≤ μ (closedBall x r) → ∃ y ∈ s, dist x y ≤ 2 * r := by
  obtain ⟨s, _, hcard, hmass, hcover⟩ := exists_finite_mass_ball_cover_on μ Set.univ hr hb
  exact ⟨s, hcard, hmass, fun x hx => hcover x (Set.mem_univ x) hx⟩
end MeasureTheory
namespace MeasureTheory
/-- With centers in any full-measure set, low-mass points control the measure
not covered by the finite ball family. -/
theorem exists_finite_mass_ball_cover_on_of_bad_mass_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {A : Set X} (hA : μ Aᶜ = 0)
    {r b : ℝ} (hr : 0 ≤ r) (hb : 0 < b)
    {ε : ℝ≥0∞} (hbad : μ {x | μ (closedBall x r) < ENNReal.ofReal b} ≤ ε) :
    ∃ s : Finset X, (s : Set X) ⊆ A ∧ (s.card : ℝ) * b ≤ 1 ∧
      (∀ y ∈ s, ENNReal.ofReal b ≤ μ (closedBall y r)) ∧
      μ (⋃ y ∈ s, closedBall y (2*r))ᶜ ≤ ε := by
  obtain ⟨s, hsA, hcard, hmass, hcover⟩ := exists_finite_mass_ball_cover_on μ A hr hb
  refine ⟨s, hsA, hcard, hmass, ?_⟩
  have hsub : (⋃ y ∈ s, closedBall y (2*r))ᶜ ⊆
      {x | μ (closedBall x r) < ENNReal.ofReal b} ∪ Aᶜ := by
    intro x hx
    by_cases hxA : x ∈ A
    · left
      by_contra h
      have hgood : ENNReal.ofReal b ≤ μ (closedBall x r) := le_of_not_gt h
      obtain ⟨y, hy, hxy⟩ := hcover x hxA hgood
      exact hx (mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy, hxy⟩⟩)
    · exact Or.inr hxA
  calc
    _ ≤ μ ({x | μ (closedBall x r) < ENNReal.ofReal b} ∪ Aᶜ) := measure_mono hsub
    _ ≤ μ {x | μ (closedBall x r) < ENNReal.ofReal b} + μ Aᶜ := measure_union_le _ _
    _ ≤ ε := by simpa [hA] using hbad
end MeasureTheory
namespace MeasureTheory
/-- A small exceptional set of low-mass points gives a finite cover outside
an equally small mass. -/
theorem exists_finite_mass_ball_cover_of_bad_mass_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {r b : ℝ} (hr : 0 ≤ r) (hb : 0 < b)
    {ε : ℝ≥0∞} (hbad : μ {x | μ (closedBall x r) < ENNReal.ofReal b} ≤ ε) :
    ∃ s : Finset X, (s.card : ℝ) * b ≤ 1 ∧
      (∀ y ∈ s, ENNReal.ofReal b ≤ μ (closedBall y r)) ∧
      μ (⋃ y ∈ s, closedBall y (2*r))ᶜ ≤ ε := by
  obtain ⟨s, hcard, hmass, hcover⟩ := exists_finite_mass_ball_cover μ hr hb
  refine ⟨s, hcard, hmass, (measure_mono ?_).trans hbad⟩
  intro x hx
  by_contra h
  have hgood : ENNReal.ofReal b ≤ μ (closedBall x r) := le_of_not_gt h
  obtain ⟨y, hy, hxy⟩ := hcover x hgood
  exact hx (mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy, hxy⟩⟩)
end MeasureTheory
