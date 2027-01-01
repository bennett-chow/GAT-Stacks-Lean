/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelPseudolocality

/-! # Original closed density and diagonal conclusions for one constructed kernel

The integrated shared proof uses the actual order-n finite parametrix and its
signed Duhamel remainder. This public conclusion exposes exactly the original
Gaussian-plus-polynomial envelope, normal-coordinate limit and both diagonal
limits for the same unique kernel, in an arbitrary finite-dimensional normed model.
-/
noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The exact original closed finite-parametrix density contract, including
both diagonal potential limits, for one constructed unique heat kernel. No
Ricci-flow equation or supplied kernel is required. -/
theorem exists_closed_kernel_original_parametrix_control
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b) :
    ∃ K : KernelFunction M, IsEvolvingHeatKernel g a b K ∧
      ClosedDensityControl g K a b ∧ DiagonalBoundaryLaw (E := E) K a b ∧
      ∀ K' : KernelFunction M, IsEvolvingHeatKernel g a b K' →
        EqOn (kernelUncurry K') (kernelUncurry K) (kernelDomain M a b) := by
  obtain ⟨K, hK, hA, hu⟩ := exists_unique_closed_kernel_for_pseudolocality g a b hab hg
  exact ⟨K, hK, hA.density, hA.diagonal, hu⟩

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
