/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure
import RicciFlow.Probability.Kernel.Density
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Actual conjugate kernel mixtures of arbitrary probabilities

Joint measurability is proved from the supplied sameK smoothness.
The actual canonical density kernel is Markov on its valid slab.
Equal-time identity and Dirac mixtures are exact.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving

namespace RicciFlow.Analysis.Heat.Evolving
open ProbabilityTheory
open scoped ProbabilityTheory
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (sliceVolume g s) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)

/-- The actual evolving conjugate kernel as a measurable kernel. At equal time
it is the identity kernel; at positive gap it uses exactly K and the earlier volume. -/
def conjugateEvolutionKernel (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) : ProbabilityTheory.Kernel M M :=
  if s = t then ProbabilityTheory.Kernel.id else
    (ProbabilityTheory.Kernel.const M (sliceVolume g s)).withDensity
      (fun x y => ENNReal.ofReal (K x t y s))

/-- Actual positive-gap joint smoothness proves measurability before withDensity
is evaluated; the construction therefore cannot fall back to a zero kernel. -/
theorem IsEvolvingHeatKernel.conjugateEvolutionKernel_apply
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (x : M) : conjugateEvolutionKernel g K s t x = conjugateKernelMeasure g K t x s := by
  rcases hst.eq_or_lt with he | hlt
  · subst t
    simp only [conjugateEvolutionKernel,ite_true,ProbabilityTheory.Kernel.id_apply,
      conjugateKernelMeasure_self]
  · let : SecondCountableTopology H := I.secondCountableTopology
    let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    have hm : Measurable (Function.uncurry (fun x y => ENNReal.ofReal (K x t y s))) :=
      ENNReal.continuous_ofReal.measurable.comp
        (hK.smooth.contMDiff_spatial has hlt htb).continuous.measurable
    rw [conjugateEvolutionKernel,ite_eq_right hlt.ne,
      ProbabilityTheory.Kernel.withDensity_apply _ hm,ProbabilityTheory.Kernel.const_apply,
      conjugateKernelMeasure_of_lt g K hlt]

/-- Every valid time slice is genuinely Markov, with mass supplied by the same K. -/
theorem IsEvolvingHeatKernel.isMarkovKernel_conjugateEvolutionKernel
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    ProbabilityTheory.IsMarkovKernel (conjugateEvolutionKernel g K s t) := by
  constructor
  intro x
  rw [hK.conjugateEvolutionKernel_apply has hst htb]
  exact hK.isProbabilityMeasure_conjugate has hst htb x

/-- The canonical kernel mixture of an arbitrary terminal probability. -/
def conjugateKernelMixture (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {a b s t : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (μ : ProbabilityMeasure M) : ProbabilityMeasure M :=
  let := hK.isMarkovKernel_conjugateEvolutionKernel has hst htb
  ⟨conjugateEvolutionKernel g K s t ∘ₘ (μ : Measure M), inferInstance⟩

/-- The underlying measure is the actual canonical kernel composition. -/
theorem coe_conjugateKernelMixture (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {a b s t : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (μ : ProbabilityMeasure M) :
    (conjugateKernelMixture g K hK has hst htb μ : Measure M) =
      conjugateEvolutionKernel g K s t ∘ₘ (μ : Measure M) := rfl

/-- At equal time the mixture is exactly the terminal probability. -/
theorem conjugateKernelMixture_self (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {a b t : ℝ} (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t) (htb : t ≤ b)
    (μ : ProbabilityMeasure M) : conjugateKernelMixture g K hK hat le_rfl htb μ = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_conjugateKernelMixture,conjugateEvolutionKernel,ite_eq_left rfl,Measure.id_comp]

/-- A terminal Dirac mixture recovers exactly the pointed conjugate probability. -/
theorem conjugateKernelMixture_dirac (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {a b s t : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x : M) :
    conjugateKernelMixture g K hK has hst htb (Measure.dirac x).toProbabilityMeasure =
      conjugateKernelProbability g K hK has hst htb x := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_conjugateKernelMixture,Measure.coe_toProbabilityMeasure]
  exact (Measure.dirac_bind (conjugateEvolutionKernel g K s t).measurable x).trans
    (hK.conjugateEvolutionKernel_apply has hst htb x)

/-- Actual mixture integration, for every genuinely integrable real test. -/
theorem integral_conjugateKernelMixture (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {a b s t : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (μ : ProbabilityMeasure M)
    (f : M → ℝ) (hf : Integrable f (conjugateKernelMixture g K hK has hst htb μ : Measure M)) :
    (∫ y, f y ∂(conjugateKernelMixture g K hK has hst htb μ : Measure M)) =
      ∫ x, ∫ y, f y ∂conjugateKernelMeasure g K t x s ∂(μ : Measure M) := by
  rw [coe_conjugateKernelMixture,Measure.comp_eq_comp_const_apply] at hf ⊢
  have h := ProbabilityTheory.Kernel.integral_comp
    (η := conjugateEvolutionKernel g K s t)
    (κ := ProbabilityTheory.Kernel.const Unit (μ : Measure M)) (a := ()) hf
  simpa only [ProbabilityTheory.Kernel.const_apply,
    hK.conjugateEvolutionKernel_apply has hst htb] using h

/-- The genuine kernel-mixture transport law for continuous tests. -/
theorem IsEvolvingHeatKernel.integral_conjugateKernelMixture_eq_heat
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (μ : ProbabilityMeasure M) (f : M → ℝ) (hf : Continuous f) :
    (∫ y, f y ∂(conjugateKernelMixture g K hK has hst htb μ : Measure M)) =
      ∫ x, kernelEvolution g K s f t x ∂(μ : Measure M) := by
  rw [integral_conjugateKernelMixture g K hK has hst htb μ f
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp only [hK.kernelEvolution_eq_integral has hst htb]
end RicciFlow.Analysis.Heat.Evolving
