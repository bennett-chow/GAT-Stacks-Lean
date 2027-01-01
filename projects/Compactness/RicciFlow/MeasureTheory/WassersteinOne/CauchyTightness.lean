/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.FiniteApproximation
import RicciFlow.MeasureTheory.Measure.FiniteBallTightness
import RicciFlow.MeasureTheory.WassersteinOne.Thickening
import Mathlib.Tactic.Linarith

/-!
# Tightness of transport-Cauchy sequences

Finite covers of one late measure transfer to all later measures through a
coupling-cost neighborhood estimate. Finitely many earlier measures are then
included in the cover. Completeness of the underlying space turns these covers
into genuine compact sets by the finite-ball tightness criterion.
-/

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory.ProbabilityMeasure

/-- Finitely many balls of any positive radius cover all but arbitrarily small
probability mass in a separable metric space. -/
theorem exists_finite_ball_cover
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : ProbabilityMeasure X)
    {r : ℝ} (hr : 0 < r) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t : Finset X, (μ : Measure X) (⋃ x ∈ t, Metric.ball x r)ᶜ < ε := by
  classical
  obtain ⟨c, s, N, hs, _, hmass⟩ := exists_finite_null_frontier_balls μ r hr ε hε
  refine ⟨(Finset.range N).image c, lt_of_le_of_lt (measure_mono ?_) hmass⟩
  apply compl_subset_compl.mpr
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨c i, Finset.mem_image.mpr ⟨i, hi, rfl⟩,
    Metric.ball_subset_ball (hs i).2.le hxi⟩

/-- The tail form of the transport-Cauchy condition implies uniform tightness. -/
theorem isTightMeasureSet_range_of_wassersteinOnePrimal_cauchy
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] (μs : ℕ → ProbabilityMeasure X)
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ n ≥ N,
      wassersteinOnePrimal (μs n) (μs N) < ε) :
    IsTightMeasureSet (range fun n => (μs n : Measure X)) := by
  classical
  apply isTightMeasureSet_of_finite_closedBall_covers
  intro r hr ε hε
  have hr2 : 0 < r / 2 := by positivity
  have he2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨N, hN⟩ := hc ((ε / 2) * ENNReal.ofReal (r / 2))
    (ENNReal.mul_pos_iff.mpr ⟨he2, by positivity⟩)
  have hex (n : ℕ) : ∃ t : Finset X,
      (μs n : Measure X) (⋃ x ∈ t, Metric.ball x (r / 2))ᶜ < ε / 2 :=
    exists_finite_ball_cover (μs n) hr2 he2
  choose t ht using hex
  let T := (Finset.range (N + 1)).biUnion t
  refine ⟨T, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hsubset (k : ℕ) (hk : k ≤ N) :
      (⋃ x ∈ t k, Metric.ball x r) ⊆ ⋃ x ∈ T, Metric.closedBall x r := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨y, Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_range.mpr (by omega), hy⟩, Metric.ball_subset_closedBall hxy⟩
  by_cases hn : n < N
  · have hsmall : (⋃ x ∈ t n, Metric.ball x (r / 2)) ⊆
        ⋃ x ∈ T, Metric.closedBall x r :=
      (iUnion₂_mono fun _ _ => Metric.ball_subset_ball (by linarith)).trans (hsubset n hn.le)
    exact ((measure_mono (compl_subset_compl.mpr hsmall)).trans (ht n).le).trans
      ENNReal.half_le_self
  · have hlate := measure_compl_thickening_le_wassersteinOnePrimal (μs n) (μs N)
      (K := ⋃ x ∈ t N, Metric.ball x (r / 2)) (isOpen_iUnion (fun _ =>
        isOpen_iUnion (fun _ => Metric.isOpen_ball))).measurableSet hr2
    have hthick : Metric.thickening (r / 2) (⋃ x ∈ t N, Metric.ball x (r / 2)) ⊆
        ⋃ x ∈ T, Metric.closedBall x r := by
      apply subset_trans _ (hsubset N le_rfl)
      simp only [Metric.thickening_iUnion]
      apply iUnion₂_mono
      intro x hx
      simpa using Metric.thickening_ball x (r / 2) (r / 2)
    calc
      (μs n : Measure X) (⋃ x ∈ T, Metric.closedBall x r)ᶜ ≤
          (μs n : Measure X)
            (Metric.thickening (r / 2) (⋃ x ∈ t N, Metric.ball x (r / 2)))ᶜ :=
        measure_mono (compl_subset_compl.mpr hthick)
      _ ≤ (μs N : Measure X) (⋃ x ∈ t N, Metric.ball x (r / 2))ᶜ +
          wassersteinOnePrimal (μs n) (μs N) / ENNReal.ofReal (r / 2) := hlate
      _ ≤ ε / 2 + ε / 2 := by
        apply add_le_add (ht N).le
        apply (ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top).mpr
        exact (hN n (Nat.le_of_not_gt hn)).le
      _ = ε := ENNReal.add_halves ε

end MeasureTheory.ProbabilityMeasure
