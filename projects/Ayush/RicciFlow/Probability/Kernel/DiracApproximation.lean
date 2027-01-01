/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.EMetricSpace.DominatedApproximation
import RicciFlow.Probability.Kernel.WeakContinuity
import RicciFlow.MeasureTheory.WassersteinOne.Space
/-! # Markov kernels from transport-dominated Dirac approximations -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace ProbabilityTheory.Kernel
/-- Transport-dominated indexed probabilities produce an actual nonexpansive
Markov kernel at every point whose Dirac mass is approximated by the source rows.
The cross-distance bound and convergence of every admissible approximation are retained. -/
theorem exists_of_dirac_approximations
    {A X Y Z : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [CompleteSpace Y]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] [StandardBorelSpace Z]
    (i : X → Z) (hi : Isometry i)
    (μ : A → ProbabilityMeasure Z) (ν : A → ProbabilityMeasure Y)
    (hbound : ∀ a b, wassersteinOnePrimal (ν a) (ν b) ≤
      wassersteinOnePrimal (μ a) (μ b))
    (happrox : ∀ x, ∃ p : ℕ → A,
      Tendsto (fun n => wassersteinOnePrimal (μ (p n))
        (Measure.dirac (i x)).toProbabilityMeasure) atTop (𝓝 0)) :
    ∃ (κ : Kernel X Y) (_ : IsMarkovKernel κ),
      LipschitzWith 1 (fun x => WassersteinOne.ofProbabilityMeasure (κ x).toProbabilityMeasure) ∧
      (∀ a x, wassersteinOnePrimal (ν a) (κ x).toProbabilityMeasure ≤
        wassersteinOnePrimal (μ a) (Measure.dirac (i x)).toProbabilityMeasure) ∧
      ∀ x (p : ℕ → A),
        Tendsto (fun n => wassersteinOnePrimal (μ (p n))
          (Measure.dirac (i x)).toProbabilityMeasure) atTop (𝓝 0) →
        Tendsto (fun n => wassersteinOnePrimal (ν (p n)) (κ x).toProbabilityMeasure)
          atTop (𝓝 0) := by
  let j (x : X) := WassersteinOne.ofProbabilityMeasure
    (Measure.dirac (i x)).toProbabilityMeasure
  have hj : Isometry j := by
    intro x y
    change wassersteinOnePrimal (Measure.dirac (i x)).toProbabilityMeasure
      (Measure.dirac (i y)).toProbabilityMeasure = edist x y
    rw [wassersteinOnePrimal_dirac]
    simpa using hi x y
  have happ (x : X) : ∃ p : ℕ → A,
      Tendsto (fun n => WassersteinOne.ofProbabilityMeasure (μ (p n))) atTop (𝓝 (j x)) := by
    obtain ⟨p, hp⟩ := happrox x
    exact ⟨p, tendsto_iff_edist_tendsto_0.mpr hp⟩
  obtain ⟨g, hg, hcross, hlim⟩ :=
    LipschitzWith.exists_extension_of_approximations j hj
      (fun a => WassersteinOne.ofProbabilityMeasure (μ a))
      (fun a => WassersteinOne.ofProbabilityMeasure (ν a)) hbound happ
  let q : X → ProbabilityMeasure Y := fun x => (g x).toProbabilityMeasure
  have hq : Continuous q := WassersteinOne.continuous_toProbabilityMeasure.comp hg.continuous
  let κ := ofContinuousProbability q hq
  refine ⟨κ, inferInstance, hg, hcross, ?_⟩
  intro x p hp
  exact tendsto_iff_edist_tendsto_0.mp
    (hlim x p (tendsto_iff_edist_tendsto_0.mpr hp))
end ProbabilityTheory.Kernel
namespace ProbabilityTheory.Kernel
/-- The cross-distance bounds determine the kernel uniquely. Neither source
measurability of the indexed rows nor target completeness is needed for uniqueness. -/
theorem eq_of_dirac_approximation_bounds
    {A X Y Z : Type*} [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [StandardBorelSpace Y]
    [PseudoMetricSpace Z] [MeasurableSpace Z]
    (i : X → Z) (μ : A → ProbabilityMeasure Z) (ν : A → ProbabilityMeasure Y)
    (happrox : ∀ x, ∃ p : ℕ → A,
      Tendsto (fun n => wassersteinOnePrimal (μ (p n))
        (Measure.dirac (i x)).toProbabilityMeasure) atTop (𝓝 0))
    (κ κ' : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel κ']
    (hκ : ∀ a x, wassersteinOnePrimal (ν a) (κ x).toProbabilityMeasure ≤
      wassersteinOnePrimal (μ a) (Measure.dirac (i x)).toProbabilityMeasure)
    (hκ' : ∀ a x, wassersteinOnePrimal (ν a) (κ' x).toProbabilityMeasure ≤
      wassersteinOnePrimal (μ a) (Measure.dirac (i x)).toProbabilityMeasure) :
    κ = κ' := by
  apply Kernel.ext
  intro x
  obtain ⟨p, hp⟩ := happrox x
  have h1 : Tendsto (fun n => WassersteinOne.ofProbabilityMeasure (ν (p n))) atTop
      (𝓝 (WassersteinOne.ofProbabilityMeasure (κ x).toProbabilityMeasure)) :=
    tendsto_iff_edist_tendsto_0.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
        (fun _ => bot_le) (fun n => hκ (p n) x))
  have h2 : Tendsto (fun n => WassersteinOne.ofProbabilityMeasure (ν (p n))) atTop
      (𝓝 (WassersteinOne.ofProbabilityMeasure (κ' x).toProbabilityMeasure)) :=
    tendsto_iff_edist_tendsto_0.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
        (fun _ => bot_le) (fun n => hκ' (p n) x))
  exact congrArg (fun q : WassersteinOne Y => (q.toProbabilityMeasure : Measure Y))
    (tendsto_nhds_unique h1 h2)
end ProbabilityTheory.Kernel
