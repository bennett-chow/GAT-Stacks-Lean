/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.Duality
import RicciFlow.Probability.Kernel.Integral
/-! # Primal transport between mixtures -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace MeasureTheory.ProbabilityMeasure
/-- Mixing two Markov kernels against the same probability measure costs at most
 the average of their rowwise primal distances. Infinite costs are allowed. -/
theorem wassersteinOnePrimal_mixtures_le_lintegral
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    (ρ : ProbabilityMeasure Y) (κ η : Kernel Y X)
    [IsMarkovKernel κ] [IsMarkovKernel η] :
    wassersteinOnePrimal (κ ∘ₘ (ρ : Measure Y)).toProbabilityMeasure
      (η ∘ₘ (ρ : Measure Y)).toProbabilityMeasure ≤
      ∫⁻ y, wassersteinOnePrimal (κ y).toProbabilityMeasure (η y).toProbabilityMeasure
        ∂(ρ : Measure Y) := by
  rw [wassersteinOnePrimal_eq_wassersteinOne, wassersteinOne_le_iff]
  intro f hf
  have hg (θ : Kernel Y X) [IsMarkovKernel θ] :
      Integrable (fun y => ∫ x, f x ∂θ y) (ρ : Measure Y) :=
    Integrable.of_bound
      ((f.continuous.stronglyMeasurable.comp_measurable measurable_snd).integral_kernel_prod_right'
        (κ := θ)).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun y =>
        (norm_integral_le_of_norm_le_const (Eventually.of_forall f.norm_coe_le_norm)).trans
          (by simp))
  simp only [Measure.coe_toProbabilityMeasure]
  rw [Measure.integral_kernel_comp (ρ : Measure Y) κ f (f.integrable _),
    Measure.integral_kernel_comp (ρ : Measure Y) η f (f.integrable _)]
  calc
    _ ≤ edist (∫ y, ∫ x, f x ∂κ y ∂(ρ : Measure Y))
        (∫ y, ∫ x, f x ∂η y ∂(ρ : Measure Y)) := by
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ y, edist (∫ x, f x ∂κ y) (∫ x, f x ∂η y) ∂(ρ : Measure Y) :=
      edist_integral_le_lintegral_edist (hg κ) (hg η)
    _ ≤ _ := lintegral_mono (fun y =>
      (edist_integral_le_wassersteinOne (κ y).toProbabilityMeasure
        (η y).toProbabilityMeasure f hf).trans (wassersteinOne_le_wassersteinOnePrimal _ _))
/-- Transport from a fixed probability measure to a mixture is bounded by the
 average transport to its individual rows. No moment hypothesis is required. -/
theorem wassersteinOnePrimal_comp_le_lintegral
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (ρ : ProbabilityMeasure Y)
    (κ : Kernel Y X) [IsMarkovKernel κ] :
    wassersteinOnePrimal μ (κ ∘ₘ (ρ : Measure Y)).toProbabilityMeasure ≤
      ∫⁻ y, wassersteinOnePrimal μ (κ y).toProbabilityMeasure ∂(ρ : Measure Y) := by
  have hh := wassersteinOnePrimal_mixtures_le_lintegral ρ (Kernel.const Y (μ : Measure X)) κ
  simpa only [Measure.const_comp, measure_univ, one_smul, Kernel.const_apply,
    ProbabilityMeasure.toProbabilityMeasure_coe] using hh
end MeasureTheory.ProbabilityMeasure
