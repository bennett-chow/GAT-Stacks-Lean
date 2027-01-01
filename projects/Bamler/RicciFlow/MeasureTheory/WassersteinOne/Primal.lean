/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.Coupling
import RicciFlow.MeasureTheory.WassersteinOne.Basic

/-!
# Wasserstein transport cost and weak duality

The primal distance is the infimum of extended first-moment costs of all actual
couplings. Bounded Lipschitz tests prove that the existing dual distance is no
larger. Equality of primal and dual distances is a separate theorem.
-/

open MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace MeasureTheory.ProbabilityMeasure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The extended 1-Wasserstein transport distance defined by coupling costs. -/
noncomputable def wassersteinOnePrimal (μ ν : ProbabilityMeasure X) : ℝ≥0∞ :=
  ⨅ (q : Measure (X × X)) (_ : q.IsCoupling (μ : Measure X) (ν : Measure X)),
    ∫⁻ p, edist p.1 p.2 ∂q

/-- Every coupling gives an upper bound for the infimum transport cost. -/
theorem wassersteinOnePrimal_le_cost (μ ν : ProbabilityMeasure X)
    {q : Measure (X × X)} (hq : q.IsCoupling (μ : Measure X) (ν : Measure X)) :
    wassersteinOnePrimal μ ν ≤ ∫⁻ p, edist p.1 p.2 ∂q :=
  iInf_le_of_le q (iInf_le _ hq)

variable [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- Every coupling cost dominates the bounded-test dual Wasserstein distance. -/
theorem wassersteinOne_le_cost_of_isCoupling (μ ν : ProbabilityMeasure X)
    {q : Measure (X × X)} (hq : q.IsCoupling (μ : Measure X) (ν : Measure X)) :
    wassersteinOne μ ν ≤ ∫⁻ p, edist p.1 p.2 ∂q := by
  let : IsProbabilityMeasure q := hq.isProbabilityMeasure
  apply (wassersteinOne_le_iff _ _ _).mpr
  intro f hf
  have hfst : (∫ p, f p.1 ∂q) = ∫ x, f x ∂(μ : Measure X) := by
    rw [← hq.fst_eq, Measure.fst,
      integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  have hsnd : (∫ p, f p.2 ∂q) = ∫ x, f x ∂(ν : Measure X) := by
    rw [← hq.snd_eq, Measure.snd,
      integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
  calc
    _ ≤ edist (∫ x, f x ∂(μ : Measure X)) (∫ x, f x ∂(ν : Measure X)) := by
      simpa only [edist_dist, Real.dist_eq] using ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ = edist (∫ p, f p.1 ∂q) (∫ p, f p.2 ∂q) := by rw [hfst, hsnd]
    _ ≤ ∫⁻ p, edist (f p.1) (f p.2) ∂q :=
      edist_integral_le_lintegral_edist
        ((f.compContinuous ⟨Prod.fst, continuous_fst⟩).integrable q)
        ((f.compContinuous ⟨Prod.snd, continuous_snd⟩).integrable q)
    _ ≤ _ := lintegral_mono fun p => by simpa using hf p.1 p.2

/-- Weak Kantorovich duality: the bounded-test distance is no larger than the
infimum of coupling costs. This does not assert the reverse inequality. -/
theorem wassersteinOne_le_wassersteinOnePrimal (μ ν : ProbabilityMeasure X) :
    wassersteinOne μ ν ≤ wassersteinOnePrimal μ ν :=
  le_iInf fun _ => le_iInf fun hq => wassersteinOne_le_cost_of_isCoupling μ ν hq

end MeasureTheory.ProbabilityMeasure
