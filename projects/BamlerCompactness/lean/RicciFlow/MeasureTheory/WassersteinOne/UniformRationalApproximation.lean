/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.UniformFiniteApproximation
import RicciFlow.MeasureTheory.WassersteinOne.FiniteRounding
import RicciFlow.MeasureTheory.WassersteinOne.Isometry
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMetric

/-!
# Uniform rational finite approximation

Combine geometric finite approximation and normalized weight rounding. The
transport estimate includes the uniform cardinality and diameter factors.
-/

open Set Metric
open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure
/-- Variance and ball-mass bounds produce finite rational probabilities with
explicit geometric and transport estimates, for every positive denominator. -/
theorem exists_rational_finite_approximation_of_variance_mass_bound
    {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : ProbabilityMeasure X)
    {A : Set X} (hA : (μ : Measure X) Aᶜ = 0)
    {r b R : ℝ} (hr : 0 ≤ r) (hb : 0 < b) (hR : 0 < R)
    {V ε : ℝ≥0∞} (hV : metricVariance (μ : Measure X) (μ : Measure X) ≤ V)
    (hsmall : V < ENNReal.ofReal b * ENNReal.ofReal R ^ 2)
    (hbad : (μ : Measure X) {x | (μ : Measure X) (closedBall x r) < ENNReal.ofReal b} ≤ ε)
    {N : ℕ} (hN : 0 < N) :
    ∃ S : Finset X, (S : Set X) ⊆ A ∧ (S.card : ℝ) ≤ 1 / b + 1 ∧
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2 * (R + r)) ∧
      ∃ (ν : ProbabilityMeasure S) (m : S → ℕ), (∑ x, m x) = N ∧
        (∀ x, (ν : Measure S).real {x} = (m x : ℝ) / N) ∧
        wassersteinOnePrimal μ (ν.map (fun x : S => (x : X))) ≤
          ENNReal.ofReal (2*r) + V ^ (1/(2 : ℝ)) * ε ^ (1/(2 : ℝ)) +
          ENNReal.ofReal (2*(R+r)) * ENNReal.ofReal ((1/b+1)/(2*N)) := by
  obtain ⟨S, hS, hcard, hdiam, ν, hν⟩ :=
    exists_finite_approximation_of_variance_mass_bound μ hA hr hb hR hV hsmall hbad
  have hD (x y : S) : edist x y ≤ ENNReal.ofReal (2*(R+r)) := by
    change edist (x : X) (y : X) ≤ _
    simpa only [edist_dist] using ENNReal.ofReal_le_ofReal
      (hdiam x x.property y y.property)
  obtain ⟨ν', m, hm, hatom, hround⟩ := exists_rational_wassersteinOnePrimal_approx ν hD hN
  refine ⟨S, hS, hcard, hdiam, ν', m, hm, hatom, ?_⟩
  apply (wassersteinOnePrimal_triangle μ (ν.map (fun x : S => (x : X)))
    (ν'.map (fun x : S => (x : X)))).trans
  apply add_le_add hν
  rw [wassersteinOnePrimal_map_eq ν ν'
    (f := fun x : S => (x : X)) isometry_subtype_coe]
  apply hround.trans
  simp only [Fintype.card_coe]
  gcongr
end MeasureTheory.ProbabilityMeasure
