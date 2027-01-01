/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.SpacetimeContinuity
import RicciFlow.Probability.Feller.Compact
/-!
# The Feller property of the actual backward heat semigroup

Compactness upgrades the proved joint continuity of the spacetime heat
action to strong continuity in the uniform norm.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open scoped Topology Manifold ContDiff
open RicciFlow.Probability RicciFlow.Probability.MarkovProcess
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual stopped spacetime heat semigroup is Feller: it preserves
continuous functions and its time orbits are continuous in the uniform norm. -/
theorem backwardHeatSemigroup_isFeller
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) : (backwardHeatSemigroup hK hg).IsFellerKernelSemigroup := by
  apply SubMarkovKernelSemigroup.isFeller_of_continuous_kernelIntegral
  intro f
  exact continuous_backwardHeatTransition_integral hK hg hab f f.continuous

end RicciFlow.Analysis.Heat.Evolving
