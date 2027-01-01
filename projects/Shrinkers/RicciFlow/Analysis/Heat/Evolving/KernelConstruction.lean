/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelAdjointTerminalData
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelDiagonal
import RicciFlow.Analysis.Heat.Evolving.KernelMovingTest
import RicciFlow.Topology.FiberBundle.Hausdorff

/-!
# The actual closed kernel and currently completed analytic outputs

Hausdorffness of the tangent bundle is derived from its genuine fiber bundle
structure. The only remaining model restriction beyond the original closed
kernel existence contract is the explicit inner-product structure on the model.
The four completed additional laws are assembled for the same actual density.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]

/-- Construct the exact original complete kernel conclusion in an
inner-product model, deriving the Hausdorff tangent bundle instead of
requiring it as an additional input. -/
theorem compactEvolvingHeatKernelConclusion_of_innerProduct
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b) : CompactEvolvingHeatKernelConclusion g a b := by
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  exact compactEvolvingHeatKernelConclusion_innerProduct g hab hg

/-- One actual constructed kernel satisfies the full original kernel
contract, exact uniqueness, and all four currently completed additional
analytic laws. Density and entropy limits are not asserted. -/
theorem exists_evolvingHeatKernel_with_four_analytic_laws
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b) :
    ∃ K : KernelFunction M, IsEvolvingHeatKernel g a b K ∧
      Pseudolocality.AdjointTerminalDataLaw g K a b ∧
      Pseudolocality.DiagonalBoundaryLaw (E := E) K a b ∧
      Pseudolocality.WeightedTerminalMassLaw g K a b ∧
      Pseudolocality.RestrictionLaw g K a b ∧
      ∀ K' : KernelFunction M, IsEvolvingHeatKernel g a b K' →
        EqOn (kernelUncurry K') (kernelUncurry K) (kernelDomain M a b) := by
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  obtain ⟨K, hK, hu⟩ := compactEvolvingHeatKernelConclusion_of_innerProduct g hab hg
  exact ⟨K, hK, hK.adjointTerminalDataLaw hg, hK.diagonalBoundaryLaw hg,
    hK.weightedTerminalMassLaw, hK.restrictionLaw hg, hu⟩

end RicciFlow.Analysis.Heat.Evolving
