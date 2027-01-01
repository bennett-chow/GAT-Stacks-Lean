/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelConstruction
import RicciFlow.Analysis.Heat.Evolving.KernelWeightedEntropy

/-!
# All original closed analytic outputs in the inner-product model

All seven fields concern the same full kernel, with the exact original local
metric hypothesis and exact uniqueness domain. The explicit inner-product
model restriction is retained visibly; general normed-model transport is a
separate obligation.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [NeZero (Module.finrank ℝ E)]

/-- All seven original laws for an already supplied full kernel. No
connectedness or nonemptiness is required for this analytic conclusion. -/
theorem analyticOutputs_of_innerProduct
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b) :
    ClosedAnalyticOutputs g K a b := by
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  exact ⟨hK.adjointTerminalDataLaw hg, hK.closedDensityControl hg,
    hK.diagonalBoundaryLaw hg, hK.weightedTerminalEntropyLaw hg, hK.closedEntropyControl hg,
    hK.weightedTerminalMassLaw, hK.restrictionLaw hg⟩

variable [ConnectedSpace M]

omit [ConnectedSpace M] in
/-- Every full kernel has all seven original analytic outputs in the
explicit inner-product model, under the original local metric hypothesis. -/
theorem closed_kernel_analytic_outputs_of_innerProduct
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) :
    closedKernelAnalysisStatement g a b := by
  intro _ hg K hK
  exact analyticOutputs_of_innerProduct hK hg

/-- One actually constructed kernel satisfies the entire original closed
kernel producer conclusion, including all seven analytic fields and exact
uniqueness, in the explicit inner-product model. -/
theorem exists_unique_closed_kernel_for_pseudolocality_of_innerProduct
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) :
    closedKernelForPseudolocalityStatement g a b := by
  intro hab hg
  obtain ⟨K, hK, hu⟩ := compactEvolvingHeatKernelConclusion_of_innerProduct g hab hg
  exact ⟨K, hK, closed_kernel_analytic_outputs_of_innerProduct g a b hab hg K hK, hu⟩

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
