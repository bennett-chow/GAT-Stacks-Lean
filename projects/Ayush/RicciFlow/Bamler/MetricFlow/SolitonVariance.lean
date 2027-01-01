/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SolitonReverse

/-!
# The variance bound for metric solitons

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Proposition 3.43, last assertion (p. 1158): if `(𝒳, (μ_t))` is a metric soliton and `𝒳` is
`H`-concentrated, then `Var(μ_t) ≤ H |t|`.

**No moment assumption.** The potential flow of an arbitrary metric soliton is not assumed to have
finite first or second moments. The printed proof's "`F^{(i)}(δ_x) → μ_{t₀}`" needs the potential
to be the finite-first-moment fixed point; that gap (G2 of the reverse-contract report) is closed
here as follows:
- The probability `μ_t` is invariant under the half-step operator of the soliton's
  self-similarities. This uses forward Proposition 3.43(c) and the reproduction law
  (`SolitonModel.halfStep_probability`).
- Invariant probability measures are unique (`SelfSimilarity.eq_fixedPoint_of_halfStep_eq`). The
  proof uses the actual Markov iterates, bounded continuous tests and dominated convergence.
- So `μ_t` is the fixed point. Its variance bound follows from the explicit iterated-kernel
  concentration estimate and weak lower semicontinuity of variance
  (`SelfSimilarity.metricVariance_fixedPoint_le`).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u v

namespace Bamler.MetricFlow

variable {I : Set ℝ}

namespace SolitonModel

variable {hI : IsSolitonTimes I} {F : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow}
  {X : Type v} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (M : SolitonModel hI F μ X)

/-- The potential flow of a metric soliton is invariant under the half-step operator of the
soliton's self-similarities. -/
theorem halfStep_probability (t : I) :
    M.selfSimilarity.halfStep t (μ.probability t) = μ.probability t := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [SelfSimilarity.coe_halfStep_eq_psi]
  have hpsi : M.selfSimilarity.psi (1 / 2) IsSolitonTimes.half_pos IsSolitonTimes.half_le_one t =
      M.psi (1 / 2) IsSolitonTimes.half_pos IsSolitonTimes.half_le_one t :=
    funext (M.selfSimilarity_psi _ _ _ t)
  rw [hpsi, M.map_psi_probability, ← μ.reproduction]

include M in
/-- **The sharp variance bound** (journal Proposition 3.43, last assertion), for an arbitrary
metric soliton model of an `H`-concentrated flow, without moment assumptions. -/
theorem metricVariance_probability_le {H : ℝ≥0} (hF : F.IsHConcentrated H) (t : I) :
    metricVariance (μ.probability t : Measure (F.Slice t)) (μ.probability t) ≤
      ENNReal.ofReal (H * |(t : ℝ)|) := by
  obtain ⟨x⟩ : Nonempty (F.Slice t) :=
    nonempty_of_isProbabilityMeasure (μ.probability t : Measure (F.Slice t))
  rw [M.selfSimilarity.eq_fixedPoint_of_halfStep_eq hF t x (M.halfStep_probability t)]
  exact M.selfSimilarity.metricVariance_fixedPoint_le hF t x

end SolitonModel

/-- **Journal Proposition 3.43, variance bound**: if `(𝒳, (μ_t))` is a metric soliton and `𝒳` is
`H`-concentrated, then `Var(μ_t) ≤ H |t|` at every time. -/
theorem IsMetricSoliton.metricVariance_le {F : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow}
    (h : IsMetricSoliton F μ) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t : I) :
    metricVariance (μ.probability t : Measure (F.Slice t)) (μ.probability t) ≤
      ENNReal.ofReal (H * |(t : ℝ)|) := by
  obtain ⟨_, _, _, _, _, ⟨M⟩⟩ := h
  exact M.metricVariance_probability_le hF t

end Bamler.MetricFlow
