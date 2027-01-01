/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianProfile
import RicciFlow.Probability.Distributions.Gaussian.Product
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Canonical Gaussian law for the explicit transport plane

The explicit density agrees with the product Gaussian and, in the Euclidean
product coordinates, with the scaled standard Gaussian. The continuous
inverse coordinate map transfers weak convergence back to the density used
by the transport profiles.
-/

noncomputable section
open MeasureTheory ProbabilityTheory WithLp
open scoped NNReal ENNReal
namespace AnalyticMMP.TerminalMetric
/-- The explicit Gaussian plane measure is the product of its variance-two marginals. -/
theorem gaussianPlaneDensity_measure_eq_product :
    (volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z))) =
      (gaussianReal 0 2).prod (gaussianReal 0 2) := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (2 : ℝ≥0) ≠ 0),
    prod_withDensity (measurable_gaussianPDF 0 2) (measurable_gaussianPDF 0 2),
    Measure.volume_eq_prod]
  congr 1
  funext z
  rw [gaussianPlaneDensity_eq_product, ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 2 _)]
  rfl
end AnalyticMMP.TerminalMetric

noncomputable section
open MeasureTheory ProbabilityTheory WithLp Filter
open scoped Topology NNReal
namespace AnalyticMMP.TerminalMetric
/-- The explicit plane density has the canonical variance-two Euclidean Gaussian law. -/
theorem map_gaussianPlaneDensity_toLp :
    (volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z))).map
      (toLp 2) =
      (stdGaussian (WithLp 2 (ℝ × ℝ))).map (fun z => Real.sqrt 2 • z) := by
  rw [gaussianPlaneDensity_measure_eq_product]
  simpa using map_prod_gaussianReal_eq_map_stdGaussian 2

/-- Euclidean Gaussian convergence gives convergence to the actual density in plane coordinates. -/
theorem tendsto_map_gaussianPlaneDensity_of_toLp
    {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : ℕ) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Z : (i : ℕ) → Ω i → ℝ × ℝ}
    (hZ : ∀ i, Measurable (Z i))
    (h : Tendsto (β := ProbabilityMeasure (WithLp 2 (ℝ × ℝ)))
      (fun i => (⟨(μ i).map (fun x => toLp 2 (Z i x)), inferInstance⟩ :
        ProbabilityMeasure (WithLp 2 (ℝ × ℝ)))) atTop
      (𝓝 (⟨(stdGaussian (WithLp 2 (ℝ × ℝ))).map (fun z => Real.sqrt 2 • z),
        inferInstance⟩ : ProbabilityMeasure (WithLp 2 (ℝ × ℝ))))) :
    Tendsto (β := ProbabilityMeasure (ℝ × ℝ))
      (fun i => (⟨(μ i).map (Z i), inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ))) atTop
      (𝓝 (⟨volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z)),
        isProbabilityMeasure_gaussianPlaneDensity⟩ : ProbabilityMeasure (ℝ × ℝ))) := by
  have hc := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
    (prod_continuous_ofLp 2 ℝ ℝ)
  have hseq (i : ℕ) :
      ProbabilityMeasure.map ((⟨(μ i).map (fun x => toLp 2 (Z i x)), inferInstance⟩ :
        ProbabilityMeasure (WithLp 2 (ℝ × ℝ)))) ofLp =
      (⟨(μ i).map (Z i), inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ)) := by
    apply Subtype.ext
    change ((μ i).map (fun x => toLp 2 (Z i x))).map ofLp = _
    simpa only [Function.comp_def, ofLp_toLp] using
      (Measure.map_map (μ := μ i) (measurable_ofLp 2 (ℝ × ℝ))
        ((measurable_toLp 2 (ℝ × ℝ)).comp (hZ i)))
  have htarget :
      ProbabilityMeasure.map ((⟨(stdGaussian (WithLp 2 (ℝ × ℝ))).map (fun z => Real.sqrt 2 • z),
        inferInstance⟩ : ProbabilityMeasure (WithLp 2 (ℝ × ℝ)))) ofLp =
      (⟨volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z)),
        isProbabilityMeasure_gaussianPlaneDensity⟩ : ProbabilityMeasure (ℝ × ℝ)) := by
    apply Subtype.ext
    change ((stdGaussian (WithLp 2 (ℝ × ℝ))).map (fun z => Real.sqrt 2 • z)).map ofLp = _
    rw [← map_gaussianPlaneDensity_toLp]
    simpa only [MeasurableEquiv.coe_toLp, MeasurableEquiv.coe_toLp_symm] using
      (MeasurableEquiv.toLp 2 (ℝ × ℝ)).map_symm_map (μ :=
        volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z)))
  simpa only [hseq, htarget] using hc
end AnalyticMMP.TerminalMetric

