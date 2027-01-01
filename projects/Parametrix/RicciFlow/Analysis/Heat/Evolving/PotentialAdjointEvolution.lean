/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelReciprocity
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts

/-!
# The actual terminal-data evolution as a reverse-kernel evolution

The original terminal-volume integral, including its equal-time identity,
is exactly the genuine reverse evolution for every reversal constant.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual terminal integral equals the actual reverse evolution also at
equal time. The reversal constant is arbitrary and the measure is exactly dg_T. -/
theorem IsEvolvingPotentialKernel.adjointEvolution_eq_reverse
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b c s T : ℝ}
    {K L : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hL : IsEvolvingPotentialKernel (fun r => g (c - r))
      (fun r x => Q (c - r) x - volumeRateWithin g a b (c - r) x) (c - b) (c - a) L)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : RicciFlow.Analysis.Parabolic.PotentialLocallySmoothOn (I := I) Q a b)
    (hT : T ∈ Ioc a b) (hs : s ∈ Icc a T) (φ : M → ℝ) (y : M) :
    Pseudolocality.adjointEvolution g K T φ s y =
      kernelEvolution (fun r => g (c - r)) L (c - T) φ (c - s) y := by
  by_cases hsT : s = T
  · simp [Pseudolocality.adjointEvolution, kernelEvolution, hsT]
  · have hst : s < T := lt_of_le_of_ne hs.2 hsT
    have he : c - s ≠ c - T := by linarith
    simp only [Pseudolocality.adjointEvolution, kernelEvolution, ite_eq_right hsT,
      ite_eq_right he, sliceVolume, show c - (c - T) = T by ring]
    apply integral_congr_ae
    filter_upwards with x
    rw [hK.reverse_adjoint_reciprocity hL hg hQ hs.1 hst hT.2 x y]

end RicciFlow.Analysis.Heat.Evolving
