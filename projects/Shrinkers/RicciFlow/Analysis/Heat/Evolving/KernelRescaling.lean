/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelParabolicScaling
import RicciFlow.Analysis.Heat.Evolving.KernelPseudolocality
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityConsumerLemmas

/-!
# The original parabolic kernel rescaling endpoint

The exact explicit rescaled density carries the full kernel contract and all
seven original analytic outputs. Its logarithmic potential is exactly the
original potential at corresponding physical times and time gaps.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open scoped ContDiff Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The exact original rescaling endpoint, in any finite-dimensional normed
model and without adding a connectedness or nonemptiness premise. -/
theorem parabolic_kernel_rescaling
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (a b c : ℝ) (hc : 0 < c) (t₀ : ℝ) :
    parabolicKernelRescalingStatement g K a b c hc t₀ := by
  intro hab hg hK
  have hscaled := isEvolvingHeatKernel_parabolic_rescale hK hab hg c hc t₀
  refine ⟨hscaled, analyticOutputs_of_full_kernel hscaled
    ((RicciFlow.Analysis.Calculus.parabolicTime c hc t₀).strictMono hab)
    (rescaledMetricFamily_locallySmooth hg c hc t₀), ?_⟩
  intro T _ p τ hτ y
  exact terminalPotential_rescaledKernel (Module.finrank ℝ E) K hc hτ.1 t₀ T p y

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
