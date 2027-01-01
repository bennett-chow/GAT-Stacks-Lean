/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelScaling
import RicciFlow.Analysis.Heat.Evolving.KernelPseudolocality
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityConsumerLemmas

/-! # The original closed parabolic kernel-rescaling interface -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The literal rescaled density carries the full kernel contract, all
seven closed analytic outputs, and the exact normalized-potential identity
in the existing rescaling interface. No second density is selected. -/
theorem parabolicKernelRescaling
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (a b c : ℝ) (hc : 0 < c) (t₀ : ℝ) :
    parabolicKernelRescalingStatement g K a b c hc t₀ := by
  intro hab hg hK
  have hscaled := hK.rescaled hab hg hc t₀
  refine ⟨hscaled, analyticOutputs_of_full_kernel hscaled
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hab t₀) hc) (hg.rescaled hc t₀), ?_⟩
  intro T _ p τ hτ y
  exact terminalPotential_rescaledKernel (Module.finrank ℝ E) K hc hτ.1 t₀ T p y

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
