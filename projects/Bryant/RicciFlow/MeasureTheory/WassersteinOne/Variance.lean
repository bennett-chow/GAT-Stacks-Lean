/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance.Moments
import RicciFlow.MeasureTheory.WassersteinOne.Integral

/-!
# Wasserstein distance and metric variance

The dual Wasserstein distance lies between root cross-variance and that quantity
minus the two root self-variances. Together with the variance triangle theorem,
these prove the dual formulation of Bamler's Lemma 2.8. The proof uses no
Kantorovich–Rubinstein equivalence or existence of an optimal coupling.
-/

open MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MeasureTheory.ProbabilityMeasure
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- The root independent-pair variance is bounded by dual Wasserstein distance
plus the two root self-variances. Infinite moments are allowed. -/
theorem metricVariance_rpow_half_le_wassersteinOne_add (μ ν : ProbabilityMeasure X) :
    metricVariance (μ : Measure X) (ν : Measure X) ^ (1 / (2 : ℝ)) ≤
      wassersteinOne μ ν +
        metricVariance (μ : Measure X) (μ : Measure X) ^ (1 / (2 : ℝ)) +
        metricVariance (ν : Measure X) (ν : Measure X) ^ (1 / (2 : ℝ)) := by
  by_cases hμ : metricVariance (μ : Measure X) (μ : Measure X) = ∞
  · simp [hμ]
  have hroot (x : X) :
      ENNReal.ofReal (metricVariance (Measure.dirac x) (μ : Measure X) ^
        (1 / (2 : ℝ))).toReal =
      metricVariance (Measure.dirac x) (μ : Measure X) ^ (1 / (2 : ℝ)) :=
    ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (metricVariance_dirac_left_ne_top_of_self_ne_top (μ : Measure X) hμ x))
  have htest := lintegral_ofReal_le_lipschitz_mul_wassersteinOne_add ν μ
    (lipschitzWith_metricVariance_dirac_rpow_half_toReal (μ : Measure X) hμ)
    (fun _ => ENNReal.toReal_nonneg)
  simp only [hroot, ENNReal.coe_one, one_mul, wassersteinOne_comm ν μ] at htest
  have hpoint (x : X) :
      metricVariance (μ : Measure X) (ν : Measure X) ^ (1 / (2 : ℝ)) ≤
        metricVariance (Measure.dirac x) (μ : Measure X) ^ (1 / (2 : ℝ)) +
        metricVariance (Measure.dirac x) (ν : Measure X) ^ (1 / (2 : ℝ)) := by
    simpa only [metricVariance_comm (μ : Measure X) (Measure.dirac x)] using
      metricVariance_rpow_half_triangle (μ : Measure X) (Measure.dirac x) (ν : Measure X)
  calc
    _ = ∫⁻ _ : X, metricVariance (μ : Measure X) (ν : Measure X) ^
        (1 / (2 : ℝ)) ∂(ν : Measure X) := by simp
    _ ≤ ∫⁻ x, metricVariance (Measure.dirac x) (μ : Measure X) ^ (1 / (2 : ℝ)) +
        metricVariance (Measure.dirac x) (ν : Measure X) ^ (1 / (2 : ℝ)) ∂(ν : Measure X) :=
      lintegral_mono hpoint
    _ = (∫⁻ x, metricVariance (Measure.dirac x) (μ : Measure X) ^
          (1 / (2 : ℝ)) ∂(ν : Measure X)) +
        ∫⁻ x, metricVariance (Measure.dirac x) (ν : Measure X) ^
          (1 / (2 : ℝ)) ∂(ν : Measure X) :=
      lintegral_add_left ((measurable_metricVariance_dirac_left (μ : Measure X)).pow_const _) _
    _ ≤ (wassersteinOne μ ν +
        ∫⁻ x, metricVariance (Measure.dirac x) (μ : Measure X) ^
          (1 / (2 : ℝ)) ∂(μ : Measure X)) +
        ∫⁻ x, metricVariance (Measure.dirac x) (ν : Measure X) ^
          (1 / (2 : ℝ)) ∂(ν : Measure X) :=
      add_le_add htest le_rfl
    _ ≤ _ := add_le_add
      (add_le_add le_rfl (lintegral_metricVariance_dirac_rpow_half_le
        (μ : Measure X) (μ : Measure X)))
      (lintegral_metricVariance_dirac_rpow_half_le (ν : Measure X) (ν : Measure X))

/-- Dual Wasserstein distance is at most the root independent-pair variance,
including when that variance is infinite. -/
theorem wassersteinOne_le_metricVariance_rpow_half (μ ν : ProbabilityMeasure X) :
    wassersteinOne μ ν ≤
      metricVariance (μ : Measure X) (ν : Measure X) ^ (1 / (2 : ℝ)) := by
  have hfirst : wassersteinOne μ ν ≤
      ∫⁻ x, ∫⁻ y, edist x y ∂(ν : Measure X) ∂(μ : Measure X) := by
    apply (wassersteinOne_le_iff _ _ _).mpr
    intro f hf
    calc
      _ ≤ edist (∫ x, f x ∂(μ : Measure X)) (∫ y, f y ∂(ν : Measure X)) := by
        simpa only [edist_dist, Real.dist_eq] using ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ = edist (∫ x, f x ∂(μ : Measure X))
          (∫ _ : X, ∫ y, f y ∂(ν : Measure X) ∂(μ : Measure X)) := by simp
      _ ≤ ∫⁻ x, edist (f x) (∫ y, f y ∂(ν : Measure X)) ∂(μ : Measure X) :=
        edist_integral_le_lintegral_edist (f.integrable _) (integrable_const _)
      _ ≤ _ := lintegral_mono fun x =>
        (by
          have h := edist_integral_le_lintegral_edist
            (integrable_const (f x) : Integrable (fun _ : X => f x) (ν : Measure X))
            (f.integrable (ν : Measure X))
          simpa using h.trans (lintegral_mono fun y => by simpa using hf x y))
  have hm := lintegral_le_lintegral_sq_rpow_half
    ((μ : Measure X).prod (ν : Measure X)) (f := fun p : X × X => edist p.1 p.2)
    (by fun_prop)
  rw [lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)] at hm
  exact hfirst.trans hm
end MeasureTheory.ProbabilityMeasure
