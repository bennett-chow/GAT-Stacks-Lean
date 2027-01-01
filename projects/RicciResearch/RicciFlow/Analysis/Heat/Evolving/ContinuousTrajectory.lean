/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.DenseTrajectory
import RicciFlow.Analysis.Heat.Evolving.SpacetimeMoment
import RicciFlow.Probability.MarkovProcess.Continuity.KolmogorovDenseTimeContinuousSupport
import Mathlib.Geometry.Manifold.WhitneyEmbedding
/-!
# Constructed continuous paths for the backward heat probabilities

A Whitney embedding and the proved uniform fourth moments supply the
Kolmogorov condition. The resulting continuous-path kernel restricts to
the actual dense-time heat law and is uniquely determined by that law.
Identification of all real-time marginals and the generator is separate.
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

/-- Almost every actual rational-time heat trajectory extends to a continuous
spacetime path. The metric used in the proof is induced by a smooth embedding;
the conclusion uses the original manifold topology. -/
theorem backwardHeatDenseTrajectory_supportedOnContinuousPaths
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) :
    MarkovProcess.Kernel.IsSupportedOnContinuousPaths
      (backwardHeatDenseTrajectory hK hg hab.le) := by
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
  apply MarkovProcess.Kernel.IsSupportedOnContinuousPaths.of_isKolmogorovCoordinate
    (backwardHeatDenseTrajectory hK hg hab.le)
  exact SubMarkovKernelSemigroup.IsConservative.kolmogorovRegular_of_hasKolmogorovMoments
    (backwardHeatSemigroup hK hg) (backwardHeatSemigroup_isConservative hK hg) hmom
/-- There exists a probability kernel on continuous paths whose rational
restriction is exactly the constructed dense-time heat law. -/
theorem exists_backwardHeatContinuousTrajectory
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) :
    ∃ κ : Kernel (Icc a b × M) (ContinuousPath (Icc a b × M)),
      IsMarkovKernel κ ∧ κ.map ContinuousPath.denseRestriction =
        backwardHeatDenseTrajectory hK hg hab.le := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab.le⟩⟩
  let default : ContinuousPath (Icc a b × M) :=
    ContinuousMap.const ℝ≥0 (Classical.choice (inferInstance : Nonempty (Icc a b × M)))
  let κ := MarkovProcess.Kernel.toContinuousPathKernel
    (backwardHeatDenseTrajectory hK hg hab.le) default
  exact ⟨κ, MarkovProcess.Kernel.isMarkovKernel_toContinuousPathKernel _ _,
    MarkovProcess.Kernel.IsSupportedOnContinuousPaths.map_denseRestriction _
      (backwardHeatDenseTrajectory_supportedOnContinuousPaths hK hg hab) default⟩

/-- One fixed choice of the proved continuous heat path kernel. The uniqueness
theorem below shows that its law does not depend on auxiliary choices. -/
def backwardHeatContinuousTrajectory
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) : Kernel (Icc a b × M) (ContinuousPath (Icc a b × M)) :=
  (exists_backwardHeatContinuousTrajectory hK hg hab).choose

/-- The constructed continuous heat path law has mass one. -/
instance backwardHeatContinuousTrajectory_markov
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) : IsMarkovKernel (backwardHeatContinuousTrajectory hK hg hab) :=
  (exists_backwardHeatContinuousTrajectory hK hg hab).choose_spec.1

/-- Restriction of the actual continuous law recovers the entire dense-time
heat trajectory law, not only its single-time marginals. -/
theorem backwardHeatContinuousTrajectory_map_denseRestriction
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) :
    (backwardHeatContinuousTrajectory hK hg hab).map ContinuousPath.denseRestriction =
      backwardHeatDenseTrajectory hK hg hab.le :=
  (exists_backwardHeatContinuousTrajectory hK hg hab).choose_spec.2

/-- At every rational elapsed time the continuous process has the actual
spacetime heat transition law. -/
theorem backwardHeatContinuousTrajectory_map_eval_dense
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) (r : DenseTime) :
    (backwardHeatContinuousTrajectory hK hg hab).map
      (ContinuousPath.eval (DenseTime.castOrderEmbedding r)) =
        backwardHeatTransition hK hg (DenseTime.castOrderEmbedding r) := by
  rw [← backwardHeatDenseTrajectory_map_eval hK hg hab.le r,
    ← backwardHeatContinuousTrajectory_map_denseRestriction hK hg hab,
    ← Kernel.map_comp_right _ ContinuousPath.measurable_denseRestriction (measurable_pi_apply r)]
  rfl

/-- The rational-time law uniquely determines the continuous heat path kernel. -/
theorem backwardHeatContinuousTrajectory_unique
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) (κ : Kernel (Icc a b × M) (ContinuousPath (Icc a b × M)))
    (hκ : κ.map ContinuousPath.denseRestriction = backwardHeatDenseTrajectory hK hg hab.le) :
    κ = backwardHeatContinuousTrajectory hK hg hab := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have he := hκ.trans (backwardHeatContinuousTrajectory_map_denseRestriction hK hg hab).symm
  ext z : 1
  apply ContinuousPath.measurableEmbedding_denseRestriction.map_injective
  have hm := congrArg (fun η : Kernel (Icc a b × M) (DenseTime → Icc a b × M) => η z) he
  simpa only [Kernel.map_apply _ ContinuousPath.measurable_denseRestriction] using hm

end RicciFlow.Analysis.Heat.Evolving
