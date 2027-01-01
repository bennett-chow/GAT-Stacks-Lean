/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelObservationJointChart
import RicciFlow.Geometry.Manifold.SmoothnessFromInverseCover

/-! # Intrinsic joint within-smoothness of the one covered kernel -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {a b : ℝ}

/-- Smoothness of the same scalar kernel on the closed observation boxes
reconstructs joint intrinsic within-smoothness on the entire positive-gap domain,
including its original outer time faces. -/
theorem contMDiffOn_kernel_of_observation_cover
    (K : KernelFunction M) (B : ι → KernelObservationBox I M a b)
    (hcover : ∀ w ∈ kernelDomain M a b, ∃ i,
      (B i).pointMap '' (B i).observationSet ∈ 𝓝[kernelDomain M a b] w)
    (hsm : ∀ i, ContDiffOn ℝ ∞ (kernelUncurry K ∘ (B i).pointMap) (B i).observationSet) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b) := by
  apply contMDiffOn_of_inverse_chart_cover (kernelUncurry K) (kernelDomain M a b)
    (fun i => (B i).jointChart) (fun i => (B i).observationSet)
    (fun i => (B i).observationSet_subset_derivativeDomain.trans
      (B i).derivativeDomain_subset_jointChart_target)
    (fun i => (B i).contMDiffOn_jointChart)
  · simpa only [KernelObservationBox.jointChart_symm_eq_pointMap] using hcover
  · simpa only [KernelObservationBox.jointChart_symm_eq_pointMap] using hsm

end RicciFlow.Analysis.Heat.Evolving
