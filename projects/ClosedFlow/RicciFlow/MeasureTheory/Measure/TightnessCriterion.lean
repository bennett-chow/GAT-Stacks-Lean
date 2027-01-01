/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.Measure.FiniteBallTightness
import RicciFlow.MeasureTheory.WassersteinOne.CauchyTightness

/-!
# Tightness from eventual compact-neighbourhood control

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 2.1(e)
(p. 1127); arXiv 2008.09298v2, `Lem_basic_measure`(e). On a complete separable metric space, a
sequence of probability measures `μᵢ` is tight if and only if for every `ε > 0` there is one
compact set `K` whose open `ε`-neighbourhood `B(K, ε)` carries all but mass `ε` of `μᵢ` for all
sufficiently late `i`.

Only the late indices are controlled. The finitely many early measures are tight individually,
and the converse direction combines both through the existing finite-ball-cover engine
`isTightMeasureSet_of_finite_closedBall_covers`.
-/

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory.ProbabilityMeasure

/-- Tight sequences satisfy the eventual compact-neighbourhood criterion, with the open
`ε`-neighbourhood; this direction needs no completeness or separability. -/
theorem eventually_measure_compl_thickening_le_of_isTight
    {X : Type*} [MetricSpace X] [MeasurableSpace X] (μs : ℕ → ProbabilityMeasure X)
    (h : IsTightMeasureSet (range fun i => (μs i : Measure X))) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧
      ∀ᶠ i in atTop, (μs i : Measure X) (Metric.thickening ε K)ᶜ ≤ ENNReal.ofReal ε := by
  obtain ⟨K, hK, hKμ⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h) _ (ENNReal.ofReal_pos.mpr hε)
  refine ⟨K, hK, Eventually.of_forall fun i => ?_⟩
  exact (measure_mono (compl_subset_compl.mpr (Metric.self_subset_thickening hε K))).trans
    (hKμ _ ⟨i, rfl⟩)

/-- The eventual compact-neighbourhood criterion implies tightness on a complete separable
metric space. -/
theorem isTight_of_eventually_measure_compl_thickening_le
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] (μs : ℕ → ProbabilityMeasure X)
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ᶠ i in atTop, (μs i : Measure X) (Metric.thickening ε K)ᶜ ≤ ENNReal.ofReal ε) :
    IsTightMeasureSet (range fun i => (μs i : Measure X)) := by
  classical
  apply isTightMeasureSet_of_finite_closedBall_covers
  intro r hr ε hε
  -- a common radius-and-mass tolerance `δ` with `2δ ≤ r` and `δ ≤ ε`
  obtain ⟨δ, hδ0, hδr, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * δ ≤ r ∧ ENNReal.ofReal δ ≤ ε := by
    rcases eq_or_ne ε ∞ with rfl | hεtop
    · exact ⟨r / 2, by positivity, by linarith, le_top⟩
    · refine ⟨min (r / 2) ε.toReal, lt_min (by positivity) (ENNReal.toReal_pos hε.ne' hεtop),
        by linarith [min_le_left (r / 2) ε.toReal], ?_⟩
      exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (ENNReal.ofReal_toReal_le)
  obtain ⟨K, hK, hKev⟩ := h δ hδ0
  obtain ⟨N, hN⟩ := eventually_atTop.mp hKev
  -- the late measures: a finite `δ`-cover of the compact set
  obtain ⟨s, -, hsfin, hKs⟩ := finite_cover_balls_of_compact hK hδ0
  -- the early measures: individual finite covers
  have hex (i : ℕ) : ∃ t : Finset X,
      (μs i : Measure X) (⋃ x ∈ t, Metric.ball x r)ᶜ < ε :=
    exists_finite_ball_cover (μs i) hr hε
  choose t ht using hex
  let T : Finset X := hsfin.toFinset ∪ (Finset.range N).biUnion t
  refine ⟨T, ?_⟩
  rintro _ ⟨i, rfl⟩
  by_cases hi : i < N
  · have hsub : (⋃ x ∈ t i, Metric.ball x r) ⊆ ⋃ x ∈ T, Metric.closedBall x r := by
      intro y hy
      obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨x, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_range.mpr hi, hx⟩), Metric.ball_subset_closedBall hxy⟩
    exact (measure_mono (compl_subset_compl.mpr hsub)).trans (ht i).le
  · have hsub : Metric.thickening δ K ⊆ ⋃ x ∈ T, Metric.closedBall x r := by
      intro y hy
      obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp hy
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (hKs hz)
      refine mem_iUnion₂.mpr ⟨x, Finset.mem_union_left _ (hsfin.mem_toFinset.mpr hx), ?_⟩
      rw [Metric.mem_closedBall]
      linarith [dist_triangle y z x, Metric.mem_ball.mp hzx]
    exact (measure_mono (compl_subset_compl.mpr hsub)).trans
      ((hN i (Nat.le_of_not_lt hi)).trans hδε)

/-- Journal Lemma 2.1(e): on a complete separable metric space, a sequence of probability
measures is tight if and only if for every `ε > 0` one compact set has open `ε`-neighbourhood
missing at most mass `ε` of all sufficiently late measures. -/
theorem isTight_iff_eventually_measure_compl_thickening_le
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] (μs : ℕ → ProbabilityMeasure X) :
    IsTightMeasureSet (range fun i => (μs i : Measure X)) ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧
        ∀ᶠ i in atTop, (μs i : Measure X) (Metric.thickening ε K)ᶜ ≤ ENNReal.ofReal ε :=
  ⟨fun h _ hε => eventually_measure_compl_thickening_le_of_isTight μs h hε,
    isTight_of_eventually_measure_compl_thickening_le μs⟩

end MeasureTheory.ProbabilityMeasure
