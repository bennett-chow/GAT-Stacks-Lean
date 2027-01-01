/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelPseudolocality
import RicciFlow.Analysis.Heat.Evolving.KernelHarnackPairing

/-! # Original closed terminal pairing without assumed entropy outputs -/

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

/-- For every nonnegative smooth initial test, the same kernel gives a genuinely
integrable nonpositive Harnack pairing and its zero terminal limit. The oldest
age face and the identically zero test are included. -/
theorem closed_kernel_terminal_pairing {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T s₀ : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hT : T ∈ Ioc a b) (p : M) (hs : s₀ ∈ Ico a T)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφpos : ∀ y, 0 ≤ φ y) :
    (∀ τ ∈ Ioc 0 (T - s₀), Integrable
      (fun y => terminalV S K p T τ y * kernelEvolution S.base.metric K s₀ φ (T - τ) y)
      (sliceVolume S.base.metric (T - τ))) ∧
    (∀ τ ∈ Ioc 0 (T - s₀), harnackPairing S K p T s₀ φ τ ≤ 0) ∧
    Tendsto (harnackPairing S K p T s₀ φ) (𝓝[Ioc (0 : ℝ) (T - s₀)] 0) (𝓝 0) := by
  have hA := analyticOutputs_of_full_kernel hK (hT.1.trans_le hT.2) hg
  exact closed_harnack_pairing S hS hreg hg hK hA.weightedEntropy hT p hs hφ hφpos

end RicciFlow.Pseudolocality.Kernel
