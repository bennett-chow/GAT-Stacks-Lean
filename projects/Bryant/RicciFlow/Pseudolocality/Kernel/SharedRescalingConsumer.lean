/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts

/-! # Restrict the unchanged shared parabolic rescaling output -/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Pseudolocality.Kernel
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The exact shared parabolic producer and its restriction output give the
same explicit rescaled kernel on any smaller positive-length slab. No new kernel
is selected and the shared producer remains an explicit premise. -/
theorem rescaled_kernel_restricted_of_shared
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {a b scale : ℝ} (hscale : 0 < scale) (t₀ : ℝ)
    (hproducer : parabolicKernelRescalingStatement g K a b scale hscale t₀)
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b)
    (hK : IsEvolvingHeatKernel g a b K)
    {c d : ℝ} (hc : scale * (a - t₀) ≤ c) (hcd : c < d) (hd : d ≤ scale * (b - t₀)) :
    IsEvolvingHeatKernel (rescaledMetricFamily g scale hscale t₀) c d
      (rescaledKernel (Module.finrank ℝ E) K scale t₀) := by
  obtain ⟨_hscaled, hA, _hpotential⟩ := hproducer hab hg hK
  exact hA.restriction c d hc hcd hd

end RicciFlow.Pseudolocality.Kernel
