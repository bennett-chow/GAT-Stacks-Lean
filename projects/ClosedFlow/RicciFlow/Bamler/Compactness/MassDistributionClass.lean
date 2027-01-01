/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Compactness.MassDistribution
import RicciFlow.Bamler.Compactness.Compactness

/-!
# Compactness with the normalized mass-distribution function
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter Metric
open scoped ENNReal Topology

universe u

namespace Bamler.Compactness
/-- The direct controlled-class inequalities are equivalent to variance and normalized
mass-distribution bounds; this is the criterion used in journal Definition 2.17. -/
theorem hasVarianceMassBounds_iff_massDistribution
    {X : Type u}
    [MetricSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (r : ℝ) (V : NNReal) (b : ℝ → ℝ)
    (hb : ∀ ε ∈ Ioc (0 : ℝ) 1, b ε ≤ 1) :
    HasVarianceMassBounds μ r V b ↔
      metricVariance (μ : Measure X) (μ : Measure X) ≤ ENNReal.ofReal ((V : ℝ)*r^2) ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal (b ε) ≤ massDistribution μ r ε := by
  unfold HasVarianceMassBounds
  apply and_congr Iff.rfl
  apply forall_congr'
  intro ε
  apply forall_congr'
  intro hε
  exact (le_massDistribution_iff μ r ε
    (by simpa using ENNReal.ofReal_le_ofReal (hb ε hε))).symm
/-- Primal transport convergence gives variance lower semicontinuity and normalized
mass-distribution upper semicontinuity: journal Lemma 2.19. -/
theorem variance_massDistribution_of_transport_convergence
    {X : Type u}
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto (fun n => wassersteinOnePrimal (μs n) μ) atTop (𝓝 0)) :
    metricVariance (μ : Measure X) (μ : Measure X) ≤
      atTop.liminf (fun n => metricVariance (μs n : Measure X) (μs n : Measure X)) ∧
    ∀ r ε : ℝ, atTop.limsup (fun n => massDistribution (μs n) r ε) ≤
      massDistribution μ r ε := by
  have hw := tendsto_of_wassersteinOnePrimal_tendsto_zero hμ
  exact ⟨metricVariance_le_liminf_of_tendsto hw hw,
    limsup_massDistribution_le_of_tendsto hw⟩
/-- Bamler's metric-measure compactness theorem with its normalized mass-distribution
function: journal Theorem 2.20, including zero variance. -/
theorem isCompact_massDistribution_class {r : ℝ} (hr : 0 < r)
    (V : NNReal) (b : ℝ → ℝ)
    (hbpos : ∀ ε ∈ Ioc (0 : ℝ) 1, 0 < b ε)
    (hbone : ∀ ε ∈ Ioc (0 : ℝ) 1, b ε ≤ 1) :
    IsCompact {p : MetricMeasureSpace.{u} |
      ∃ M : MetricProbabilitySpace.{u}, (M.probability : Measure M.Space).IsOpenPosMeasure ∧
        metricVariance (M.probability : Measure M.Space) (M.probability : Measure M.Space) ≤
          ENNReal.ofReal ((V : ℝ)*r^2) ∧
        (∀ ε ∈ Ioc (0 : ℝ) 1,
          ENNReal.ofReal (b ε) ≤ massDistribution M.probability r ε) ∧
        MetricMeasureSpace.ofProbabilityMeasure M.probability = p} := by
  have heq : {p : MetricMeasureSpace.{u} |
      ∃ M : MetricProbabilitySpace.{u}, (M.probability : Measure M.Space).IsOpenPosMeasure ∧
        metricVariance (M.probability : Measure M.Space) (M.probability : Measure M.Space) ≤
          ENNReal.ofReal ((V : ℝ)*r^2) ∧
        (∀ ε ∈ Ioc (0 : ℝ) 1,
          ENNReal.ofReal (b ε) ≤ massDistribution M.probability r ε) ∧
        MetricMeasureSpace.ofProbabilityMeasure M.probability = p} =
      metricMeasureClass r V b := by
    ext p
    constructor
    · rintro ⟨M,hm,hv,hb,hp⟩
      exact ⟨M,hm,(hasVarianceMassBounds_iff_massDistribution M.probability r V b hbone).mpr
        ⟨hv,hb⟩,hp⟩
    · rintro ⟨M,hm,hb,hp⟩
      have h := (hasVarianceMassBounds_iff_massDistribution M.probability r V b hbone).mp hb
      exact ⟨M,hm,h.1,h.2,hp⟩
  rw [heq]
  exact isCompact_metricMeasureClass hr V b hbpos
end Bamler.Compactness
