/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Compactness.FiniteApproximation
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientReduction

/-!
# Bamler's finite measured approximation with Gromov-Wasserstein comparison

This supplies the remaining common-embedding comparison in the source lemma
`Lem_approx_mms_by_finite_mms` (journal Lemma 2.21). The finite approximation
and all uniform constants are produced by the previously verified theorem.
-/

open MeasureTheory ProbabilityMeasure Set Metric
open scoped ENNReal NNReal

universe u

namespace Bamler.Compactness

/-- Bamler's uniform finite measured approximation, including both the
same-space transport estimate and its Gromov-Wasserstein comparison. -/
theorem exists_uniform_finite_measured_approximation
    (r α : ℝ) (hr : 0 < r) (hα : 0 < α) (V : ℝ≥0)
    (b : ℝ → ℝ) (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, 0 < b δ) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (X : Type u) [MetricSpace X] [CompleteSpace X] [MeasurableSpace X]
        [BorelSpace X] [SecondCountableTopology X] (μ : ProbabilityMeasure X),
        metricVariance (μ : Measure X) (μ : Measure X) ≤ ENNReal.ofReal ((V : ℝ)*r^2) →
        (∀ δ ∈ Ioc (0 : ℝ) 1, (μ : Measure X)
          {x | (μ : Measure X) (closedBall x (δ*r)) < ENNReal.ofReal (b δ)} ≤
            ENNReal.ofReal δ) →
        ∃ S : Finset X, (S : Set X) ⊆ (μ : Measure X).support ∧ S.card ≤ N ∧
          (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ N*r) ∧
          ∃ (ν : ProbabilityMeasure S) (m : S → ℕ), (∑ x, m x) = N ∧
            (∀ x, (ν : Measure S).real {x} = (m x : ℝ) / N) ∧
            gromovWassersteinOne μ ν ≤ wassersteinOnePrimal μ (ν.map (fun x : S => (x : X))) ∧
            wassersteinOnePrimal μ (ν.map (fun x : S => (x : X))) ≤ ENNReal.ofReal (α*r) := by
  obtain ⟨N, hN, happrox⟩ := exists_uniform_rational_finite_approximation r α hr hα V b hb
  refine ⟨N, hN, ?_⟩
  intro X _ _ _ _ _ μ hvar hmass
  obtain ⟨S, hS, hcard, hdiam, ν, m, hm, hatom, hcost⟩ := happrox X μ hvar hmass
  exact ⟨S, hS, hcard, hdiam, ν, m, hm, hatom,
    gromovWassersteinOne_le_wassersteinOnePrimal_map μ ν
      (f := fun x : S => (x : X)) isometry_subtype_coe, hcost⟩

end Bamler.Compactness
