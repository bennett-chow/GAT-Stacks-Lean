/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelPseudolocality

/-! # Original signed weighted entropy contract and its absolute tail control -/

noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped ContDiff Topology Manifold
namespace RicciFlow.Pseudolocality.Kernel
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual supplied kernel has the original signed moving-weight entropy
limit, its Gaussian entropy envelope, and ordered small-time absolute tail law.
No Ricci equation, positive-weight assumption or heat equation is required. -/
theorem closed_kernel_weighted_entropy_and_tails
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel g a b K) :
    WeightedTerminalEntropyLaw g K a b ∧ ClosedEntropyControl g K a b := by
  have hA := analyticOutputs_of_full_kernel hK hab hg
  exact ⟨hA.weightedEntropy, hA.entropyControl⟩

end RicciFlow.Pseudolocality.Kernel
