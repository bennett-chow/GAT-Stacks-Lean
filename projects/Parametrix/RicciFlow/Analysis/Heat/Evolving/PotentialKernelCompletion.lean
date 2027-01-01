/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelContract
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelPositive
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelWeakEarlier
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelSmoothSolutions

/-! # Full completion of the same actual general-potential kernel -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry RicciFlow.Analysis.Parabolic
open scoped ContDiff Manifold
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

/-- Every actual classical potential core on a closed connected manifold is
already a full potential kernel under local smoothness of its coefficients.
Every asserted field concerns that same supplied density. -/
theorem IsClassicalPotentialKernelCore.isEvolvingPotentialKernel_innerProduct
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ}
    {a b : ℝ} {K : KernelFunction M} (hK : IsClassicalPotentialKernelCore g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : PotentialLocallySmoothOn (I := I) Q a b) : IsEvolvingPotentialKernel g Q a b K := by
  exact ⟨hK, hK.kernelSmoothOn hg hQ, hK.positive_innerProduct hg hQ,
    hK.adjoint hg hQ, hK.smoothPositiveTimeData_innerProduct hg hQ,
    hK.smoothInitial_innerProduct hg hQ, fun _ ht => hK.weakEarlier hg hQ ht,
    fun _ hs => hK.weakLater_innerProduct hg hQ hs⟩

end RicciFlow.Analysis.Heat.Evolving
