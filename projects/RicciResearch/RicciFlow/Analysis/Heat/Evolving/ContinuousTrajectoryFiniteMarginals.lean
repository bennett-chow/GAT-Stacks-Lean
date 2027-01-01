/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ContinuousTrajectory
import RicciFlow.Analysis.Heat.Evolving.SpacetimeFeller
import RicciFlow.Probability.MarkovProcess.Trajectory.FellerFiniteMarginals
/-!
# All real-time finite-dimensional laws of the continuous heat process

The constructed continuous heat path law has the iterated actual transition
law at every finite set of nonnegative real times. Its identification with
the general Feller trajectory uses the already proved dense-restriction
uniqueness; no new choice of a heat path law is introduced.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open scoped Topology Manifold ContDiff NNReal ENNReal
open RicciFlow.Probability RicciFlow.Probability.MarkovProcess
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At every finite set of real elapsed times, the joint law of the actual
continuous heat path is the finite-set kernel of its heat semigroup. -/
theorem backwardHeatContinuousTrajectory_map_finiteTimeSet
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) (J : Finset ℝ≥0) :
    (backwardHeatContinuousTrajectory hK hg hab).map
      (ContinuousPath.finiteEvaluation (fun r : J => (r : ℝ≥0))) =
        SubMarkovKernelSemigroup.finiteSetKernel (backwardHeatSemigroup hK hg) J := by
  obtain ⟨n, ψ, hψ, he, _⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  let : MetricSpace M := he.isEmbedding.comapMetricSpace ψ
  have hiso : Isometry ψ := he.isEmbedding.to_isometry
  let : CompleteSpace M := inferInstance
  let : SecondCountableTopology M := inferInstance
  let : StandardBorelSpace M := inferInstance
  let : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab.le⟩⟩
  have hi : Isometry (fun z : Icc a b × M => ((z.1 : ℝ), ψ z.2)) :=
    isometry_subtype_coe.prodMap hiso
  obtain ⟨C, hC⟩ := exists_uniform_backwardHeatTransition_fourth_lintegral hK hg hab ψ hψ
  have hmom : (backwardHeatSemigroup hK hg).HasKolmogorovMoments 4 2 C := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    intro h z
    simpa only [hi.edist_eq, backwardHeatSemigroup] using! hC h z
  have hreg := SubMarkovKernelSemigroup.IsConservative.kolmogorovRegular_of_hasKolmogorovMoments
    (backwardHeatSemigroup hK hg) (backwardHeatSemigroup_isConservative hK hg) hmom
  let default : ContinuousPath (Icc a b × M) :=
    ContinuousMap.const ℝ≥0 (Classical.choice (inferInstance : Nonempty (Icc a b × M)))
  have hid : SubMarkovKernelSemigroup.IsConservative.continuousPathTrajectory
      (backwardHeatSemigroup hK hg) (backwardHeatSemigroup_isConservative hK hg) default =
        backwardHeatContinuousTrajectory hK hg hab := by
    apply backwardHeatContinuousTrajectory_unique hK hg hab
    exact MarkovProcess.Kernel.IsSupportedOnContinuousPaths.map_denseRestriction _
      (backwardHeatDenseTrajectory_supportedOnContinuousPaths hK hg hab) default
  rw [← hid]
  exact (backwardHeatSemigroup_isFeller hK hg hab).continuousPathTrajectory_map_finiteTimeSet
    (backwardHeatSemigroup hK hg) (backwardHeatSemigroup_isConservative hK hg) default hreg J

end RicciFlow.Analysis.Heat.Evolving
