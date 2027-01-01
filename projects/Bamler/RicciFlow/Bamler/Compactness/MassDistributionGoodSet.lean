/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Compactness.MassDistribution
/-! # A closed good set from the mass-distribution function -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.Compactness
/-- A lower mass-distribution bound produces a closed nonempty set with small exceptional mass
and uniformly positive closed-ball masses. -/
theorem exists_closed_massDistribution_good_set {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) (r ε : ℝ)
    (hε : ε < 1) {b : ℝ≥0∞} (hb : b ≤ massDistribution μ r ε) :
    ∃ W : Set X, IsClosed W ∧ W.Nonempty ∧
      (μ : Measure X) Wᶜ ≤ ENNReal.ofReal ε ∧
      ∀ x ∈ W, b ≤ (μ : Measure X) (Metric.closedBall x (ε * r)) := by
  let W : Set X := {x | b ≤ (μ : Measure X) (Metric.closedBall x (ε * r))}
  have hclosed : IsClosed W :=
    ((upperSemicontinuous_measure_closedBall (ε * r)).isClosed_preimage b).preimage
      (continuous_const.prodMk continuous_id)
  have hmass : (μ : Measure X) Wᶜ ≤ ENNReal.ofReal ε := by
    simpa only [W, Set.compl_ofPred, not_le] using
      (le_massDistribution_iff μ r ε (hb.trans (massDistribution_le_one μ r ε))).mp hb
  have hne : W.Nonempty := by
    by_contra h
    have hempty := Set.not_nonempty_iff_eq_empty.mp h
    rw [hempty, compl_empty, measure_univ] at hmass
    exact not_le_of_gt (ENNReal.ofReal_lt_one.mpr hε) hmass
  exact ⟨W, hclosed, hne, hmass, fun _ hx => hx⟩
end Bamler.Compactness
