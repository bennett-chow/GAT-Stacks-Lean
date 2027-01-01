/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.Primal
import RicciFlow.MeasureTheory.WassersteinP.PowerMean

/-!
# Primal `p`-Wasserstein transport distance

For a real exponent `p`, the primal `p`-Wasserstein distance between two
probability measures is the `p`-th root of the infimum of the `p`-th power
transport costs `∫⁻ edist ^ p` over all actual couplings. Extended values are
allowed; no finite-moment hypothesis is imposed. This is the distance `d_{W_p}`
recalled before journal Proposition 2.3.

For `p = 1` the definition agrees with `wassersteinOnePrimal`. For positive
exponents the root commutes with the infimum, and by the power-mean inequality
the distance is monotone in the exponent; in particular it dominates the
first-moment distance for `1 ≤ p`.
-/

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The extended primal `p`-Wasserstein transport distance: the `p`-th root of
the infimum of `p`-th power coupling costs over all actual couplings. -/
noncomputable def wassersteinPrimal (p : ℝ) (μ ν : ProbabilityMeasure X) : ℝ≥0∞ :=
  (⨅ (q : Measure (X × X)) (_ : q.IsCoupling (μ : Measure X) (ν : Measure X)),
    ∫⁻ z, edist z.1 z.2 ^ p ∂q) ^ (1 / p)

/-- For a positive exponent, the `p`-th root of the infimum of coupling costs is
the infimum of the `p`-th roots. -/
theorem wassersteinPrimal_eq_iInf {p : ℝ} (hp : 0 < p) (μ ν : ProbabilityMeasure X) :
    wassersteinPrimal p μ ν =
      ⨅ (q : Measure (X × X)) (_ : q.IsCoupling (μ : Measure X) (ν : Measure X)),
        (∫⁻ z, edist z.1 z.2 ^ p ∂q) ^ (1 / p) := by
  let e := ENNReal.orderIsoRpow (1 / p) (one_div_pos.mpr hp)
  change e _ = _
  simp only [e.map_iInf]
  rfl

/-- Every coupling bounds the distance by the root of its `p`-th power cost. -/
theorem wassersteinPrimal_le_cost {p : ℝ} (hp : 0 ≤ p) (μ ν : ProbabilityMeasure X)
    {q : Measure (X × X)} (hq : q.IsCoupling (μ : Measure X) (ν : Measure X)) :
    wassersteinPrimal p μ ν ≤ (∫⁻ z, edist z.1 z.2 ^ p ∂q) ^ (1 / p) :=
  ENNReal.rpow_le_rpow (iInf_le_of_le q (iInf_le _ hq)) (one_div_nonneg.mpr hp)

/-- A strict upper bound on the distance is witnessed by an actual coupling. -/
theorem exists_isCoupling_rpow_cost_lt {p : ℝ} (hp : 0 < p) {μ ν : ProbabilityMeasure X}
    {r : ℝ≥0∞} (h : wassersteinPrimal p μ ν < r) :
    ∃ q : Measure (X × X), q.IsCoupling (μ : Measure X) (ν : Measure X) ∧
      (∫⁻ z, edist z.1 z.2 ^ p ∂q) ^ (1 / p) < r := by
  rw [wassersteinPrimal_eq_iInf hp] at h
  simpa only [iInf_lt_iff, exists_prop] using h

/-- For the exponent one, the primal `p`-distance is the primal first-moment
distance. -/
@[simp] theorem wassersteinPrimal_one (μ ν : ProbabilityMeasure X) :
    wassersteinPrimal 1 μ ν = wassersteinOnePrimal μ ν := by
  simp only [wassersteinPrimal, wassersteinOnePrimal, ENNReal.rpow_one, div_one]

variable [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- The primal `p`-distance is monotone in the exponent among positive
exponents, by the power-mean inequality on each probability coupling. -/
theorem wassersteinPrimal_le_wassersteinPrimal {p p' : ℝ} (hp : 0 < p) (hpp' : p ≤ p')
    (μ ν : ProbabilityMeasure X) :
    wassersteinPrimal p μ ν ≤ wassersteinPrimal p' μ ν := by
  rw [wassersteinPrimal_eq_iInf (hp.trans_le hpp')]
  refine le_iInf fun q => le_iInf fun hq => ?_
  have : IsProbabilityMeasure q := hq.isProbabilityMeasure
  refine (wassersteinPrimal_le_cost hp.le μ ν hq).trans ?_
  simpa [eLpNorm'_eq_lintegral_enorm] using eLpNorm'_le_eLpNorm'_of_exponent_le hp hpp' q
    measurable_edist.aemeasurable.aestronglyMeasurable

/-- The primal first-moment distance is at most the primal `p`-distance for
every real `1 ≤ p`. -/
theorem wassersteinOnePrimal_le_wassersteinPrimal {p : ℝ} (hp : 1 ≤ p)
    (μ ν : ProbabilityMeasure X) :
    wassersteinOnePrimal μ ν ≤ wassersteinPrimal p μ ν := by
  simpa only [wassersteinPrimal_one] using wassersteinPrimal_le_wassersteinPrimal one_pos hp μ ν

end MeasureTheory.ProbabilityMeasure
