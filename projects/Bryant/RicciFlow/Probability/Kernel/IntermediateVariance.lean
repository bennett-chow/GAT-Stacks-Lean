/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.MixtureVariance
import RicciFlow.MeasureTheory.WassersteinOne.PrimalTopology
/-! # Reproduction through a concentrating intermediate space -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace ProbabilityTheory.Kernel
/-- A uniform rowwise transport bound survives composition with any Markov kernel. -/
theorem wassersteinOnePrimal_comp_comp_le_of_row_bound
    {X Y Z : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (κ η : Kernel Y X) [IsMarkovKernel κ] [IsMarkovKernel η]
    (ρ : Kernel Z Y) [IsMarkovKernel ρ] (c : ℝ≥0∞)
    (hc : ∀ y, wassersteinOnePrimal (κ y).toProbabilityMeasure
      (η y).toProbabilityMeasure ≤ c) (z : Z) :
    wassersteinOnePrimal ((κ ∘ₖ ρ) z).toProbabilityMeasure
      ((η ∘ₖ ρ) z).toProbabilityMeasure ≤ c := by
  calc
    _ ≤ ∫⁻ y, wassersteinOnePrimal (κ y).toProbabilityMeasure
        (η y).toProbabilityMeasure ∂ρ z :=
      wassersteinOnePrimal_mixtures_le_lintegral (ρ z).toProbabilityMeasure κ η
    _ ≤ ∫⁻ _ : Y, c ∂ρ z := lintegral_mono hc
    _ = c := by simp
/-- Factorizations through varying measurable intermediate spaces determine a new
 composition law when the intermediate rows have vanishing uniform self-variance
 and satisfy the Dirac comparison. The desired composition is a conclusion. -/
theorem comp_eq_of_intermediate_variance_limits
    {X Y T : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace T]
    (Z : ℕ → Type*) [∀ n, MeasurableSpace (Z n)]
    (η : Kernel T X) (β : Kernel T Y) (κ : Kernel Y X)
    [IsMarkovKernel η] [IsMarkovKernel β] [IsMarkovKernel κ]
    (α : ∀ n, Kernel (Z n) X) (b : ∀ n, Kernel (Z n) Y) (γ : ∀ n, Kernel T (Z n))
    [∀ n, IsMarkovKernel (α n)] [∀ n, IsMarkovKernel (b n)]
    [∀ n, IsMarkovKernel (γ n)]
    (hη : ∀ n, α n ∘ₖ γ n = η) (hβ : ∀ n, b n ∘ₖ γ n = β)
    (hcross : ∀ n z y, wassersteinOnePrimal (α n z).toProbabilityMeasure
      (κ y).toProbabilityMeasure ≤
        wassersteinOnePrimal (b n z).toProbabilityMeasure (Measure.dirac y).toProbabilityMeasure)
    (c : ℕ → ℝ≥0∞) (hc : Tendsto c atTop (𝓝 0))
    (hv : ∀ n z, metricVariance (b n z) (b n z) ≤ c n) :
    κ ∘ₖ β = η := by
  apply Kernel.ext
  intro x
  have hbound (n : ℕ) :
      wassersteinOnePrimal (η x).toProbabilityMeasure ((κ ∘ₖ β) x).toProbabilityMeasure ≤
        c n ^ (1 / (2 : ℝ)) := by
    have hb (z : Z n) :
        wassersteinOnePrimal (α n z).toProbabilityMeasure
          ((κ ∘ₖ b n) z).toProbabilityMeasure ≤ c n ^ (1 / (2 : ℝ)) :=
      (wassersteinOnePrimal_comp_le_sqrt_variance_of_dirac_bound
        (α n z).toProbabilityMeasure (b n z).toProbabilityMeasure κ (hcross n z)).trans
        (ENNReal.rpow_le_rpow (hv n z) (by positivity))
    have hh := wassersteinOnePrimal_comp_comp_le_of_row_bound (α n) (κ ∘ₖ b n)
      (γ n) (c n ^ (1 / (2 : ℝ))) hb x
    simpa only [hη n, Kernel.comp_assoc, hβ n] using hh
  have hlim : Tendsto (fun n => c n ^ (1 / (2 : ℝ))) atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa [Function.comp_def] using
      (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).continuousAt.tendsto.comp hc
  have hz : wassersteinOnePrimal (η x).toProbabilityMeasure
      ((κ ∘ₖ β) x).toProbabilityMeasure = 0 :=
    le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hbound)) bot_le
  exact congrArg (fun μ : ProbabilityMeasure X => (μ : Measure X))
    ((wassersteinOnePrimal_eq_zero_iff _ _).mp hz).symm
end ProbabilityTheory.Kernel
