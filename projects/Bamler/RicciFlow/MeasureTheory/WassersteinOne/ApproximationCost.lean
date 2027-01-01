/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMap
import RicciFlow.MeasureTheory.MetricVariance
import RicciFlow.MeasureTheory.Integral.SecondMomentTail

/-!
# Finite approximations in primal Wasserstein distance
-/

set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal Topology

namespace MeasureTheory.ProbabilityMeasure

/-- A measurable approximation is close in transport when its exceptional set
has small mass. -/
theorem wassersteinOnePrimal_map_self_le_of_approx
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : ProbabilityMeasure X) {f : X → X}
    (hf : Measurable f) {s : Set X} (hs : MeasurableSet s) (x₀ : X) (ε : ℝ≥0∞)
    (hnear : ∀ x ∈ s, edist x (f x) ≤ ε) (hfar : ∀ x ∉ s, f x = x₀) :
    wassersteinOnePrimal μ (μ.map f) ≤ ε +
      metricVariance (Measure.dirac x₀) (μ : Measure X) ^ (1 / (2 : ℝ)) *
        ((μ : Measure X) sᶜ) ^ (1 / (2 : ℝ)) := by
  apply (wassersteinOnePrimal_map_self_le μ hf).trans
  rw [← lintegral_add_compl _ hs]
  apply add_le_add
  · have hμs : (μ : Measure X) s ≤ 1 := by
      simpa using (measure_mono (μ := (μ : Measure X)) (Set.subset_univ s))
    calc
      (∫⁻ x in s, edist x (f x) ∂(μ : Measure X)) ≤ ∫⁻ _ in s, ε ∂(μ : Measure X) :=
        lintegral_mono_ae ((ae_restrict_mem hs).mono hnear)
      _ = ε * (μ : Measure X) s := by simp
      _ ≤ ε * 1 := mul_le_mul le_rfl hμs bot_le bot_le
      _ = ε := mul_one _
  · calc
      (∫⁻ x in sᶜ, edist x (f x) ∂(μ : Measure X)) =
          ∫⁻ x in sᶜ, edist x₀ x ∂(μ : Measure X) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hs.compl] with x hx
        rw [hfar x hx, edist_comm]
      _ ≤ _ := by
        simpa only [metricVariance_dirac_left] using
          setLIntegral_le_lintegral_sq_rpow_half_mul (μ : Measure X)
            (f := fun x => edist x₀ x) (by fun_prop) sᶜ

end MeasureTheory.ProbabilityMeasure
