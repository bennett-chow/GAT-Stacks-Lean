/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMixture
import RicciFlow.Analysis.Heat.Evolving.KernelComposition

/-! # Composition of the actual conjugate probability mixtures

One supplied kernel is used throughout. Both equal-time endpoints are allowed.
No connectedness or super-Ricci assumption is needed for the composition law.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Mixing an actual conjugate probability gives the longer actual conjugate probability. -/
theorem IsEvolvingHeatKernel.conjugateKernelMixture_conjugate
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s r t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsr : s ≤ r)
    (hrt : r ≤ t) (htb : t ≤ b) (x : M) :
    conjugateKernelMixture g K hK has hsr (hrt.trans htb)
      (conjugateKernelProbability g K hK (has.trans hsr) hrt htb x) =
      conjugateKernelProbability g K hK has (hsr.trans hrt) htb x := by
  rcases hsr.eq_or_lt with heq | hsr
  · subst r
    exact conjugateKernelMixture_self g K hK has (hrt.trans htb) _
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : TopologicalSpace.MetrizableSpace M :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [hK.integral_conjugateKernelMixture_eq_heat has hsr.le (hrt.trans htb) _ f f.continuous]
  change (∫ y, kernelEvolution g K s f r y ∂conjugateKernelMeasure g K t x r) =
    ∫ y, f y ∂conjugateKernelMeasure g K t x s
  rw [hK.integral_kernelEvolution has hsr hrt htb f f.continuous x,
    hK.kernelEvolution_eq_integral has (hsr.le.trans hrt) htb]
end RicciFlow.Analysis.Heat.Evolving

