/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelPseudolocality
import RicciFlow.Analysis.Heat.Evolving.KernelHarnack

/-! # Original closed Harnack contract in forward-time variables -/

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

/-- The actual supplied kernel has the pointwise Harnack sign at every original
forward time before its pole, including the original initial slice. No entropy
or Harnack output is an input. -/
theorem closed_kernel_harnack_at_original_time {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T s : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hT : T ∈ Ioc a b) (hs : s ∈ Ico a T) (p x : M) :
    terminalV S K p T (T - s) x ≤ 0 := by
  have hA := analyticOutputs_of_full_kernel hK (hT.1.trans_le hT.2) hg
  exact terminalV_nonpos S hS hreg hg hK hA.weightedEntropy hT
    ⟨sub_pos.mpr hs.2, sub_le_sub_left hs.1 T⟩ p x

end RicciFlow.Pseudolocality.Kernel
