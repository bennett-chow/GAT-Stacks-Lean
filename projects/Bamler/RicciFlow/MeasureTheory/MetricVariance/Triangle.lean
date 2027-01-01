/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# The square-root metric-variance triangle inequality

The independent triple product reduces the triangle inequality to extended
Minkowski. Infinite second moments are retained. This is the first assertion
of Bamler's compactness paper, Lemma 2.8 (arXiv v2 and Inventiones editions).
-/

open scoped ENNReal

namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- The square root of the independent-pair second moment satisfies the triangle
inequality on probability measures, including infinite moments. -/
theorem metricVariance_rpow_half_triangle
    (μ ν ξ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ξ] :
    metricVariance μ ξ ^ (1 / (2 : ℝ)) ≤
      metricVariance μ ν ^ (1 / (2 : ℝ)) + metricVariance ν ξ ^ (1 / (2 : ℝ)) := by
  let ρ := μ.prod (ν.prod ξ)
  have h13 : (∫⁻ p : X × X × X, edist p.1 p.2.2 ^ 2 ∂ρ) =
      metricVariance μ ξ := by
    dsimp [ρ]
    rw [lintegral_prod _ (by fun_prop)]
    unfold metricVariance
    apply lintegral_congr
    intro x
    rw [lintegral_prod _ (by fun_prop)]
    simp
  have h12 : (∫⁻ p : X × X × X, edist p.1 p.2.1 ^ 2 ∂ρ) =
      metricVariance μ ν := by
    dsimp [ρ]
    rw [lintegral_prod _ (by fun_prop)]
    unfold metricVariance
    apply lintegral_congr
    intro x
    rw [lintegral_prod _ (by fun_prop)]
    simp
  have h23 : (∫⁻ p : X × X × X, edist p.2.1 p.2.2 ^ 2 ∂ρ) =
      metricVariance ν ξ := by
    dsimp [ρ]
    rw [lintegral_prod _ (by fun_prop)]
    simp only [lintegral_const, measure_univ, mul_one]
    exact lintegral_prod _ (by fun_prop)
  have h := ENNReal.lintegral_Lp_add_le (μ := ρ) (p := 2)
    (f := fun p : X × X × X => edist p.1 p.2.1)
    (g := fun p : X × X × X => edist p.2.1 p.2.2)
    (by fun_prop) (by fun_prop) (by norm_num)
  simp only [Pi.add_apply, ENNReal.rpow_two, h12, h23] at h
  rw [← h13]
  have hmono : (∫⁻ p : X × X × X, edist p.1 p.2.2 ^ 2 ∂ρ) ≤
      ∫⁻ p : X × X × X, (edist p.1 p.2.1 + edist p.2.1 p.2.2) ^ 2 ∂ρ :=
    lintegral_mono fun p => pow_le_pow_left' (edist_triangle p.1 p.2.1 p.2.2) 2
  exact (ENNReal.rpow_le_rpow hmono (by norm_num)).trans h
end MeasureTheory
