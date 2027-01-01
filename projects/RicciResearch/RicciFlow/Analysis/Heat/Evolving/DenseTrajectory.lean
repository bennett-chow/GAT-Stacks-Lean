/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.SpacetimeTransition
import RicciFlow.Probability.MarkovProcess.DenseTime.TwoPointMarginals
/-!
# The actual rational-time backward heat trajectory

The stopped spacetime heat semigroup constructs one probability law on all
nonnegative rational times. Its one-time and two-time marginals are proved
from the constructed law. In particular its spatial endpoint is the actual
conjugate heat probability. Continuity of paths is a separate next step.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open scoped Topology Manifold ContDiff NNReal ENNReal
open RicciFlow.Probability RicciFlow.Probability.MarkovProcess
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}

include I in
omit [IsManifold I ∞ M] in
private theorem manifold_standardBorel : StandardBorelSpace M := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  infer_instance

variable [Nonempty M]

/-- The actual rational-time trajectory kernel of the stopped backward
heat semigroup, constructed by finite-history disintegration. -/
def backwardHeatDenseTrajectory (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a ≤ b) :
    Kernel (Icc a b × M) (DenseTime → Icc a b × M) := by
  let : StandardBorelSpace M := manifold_standardBorel (I := I)
  let : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  exact SubMarkovKernelSemigroup.IsConservative.denseTimeTrajectory
    (backwardHeatSemigroup hK hg) (backwardHeatSemigroup_isConservative hK hg)
    DenseTime.enumeration DenseTime.castOrderEmbedding.toEmbedding

/-- The constructed trajectory law is a probability measure at each source. -/
instance backwardHeatDenseTrajectory_markov (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a ≤ b) :
    IsMarkovKernel (backwardHeatDenseTrajectory hK hg hab) := by
  let : StandardBorelSpace M := manifold_standardBorel (I := I)
  let : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  dsimp only [backwardHeatDenseTrajectory]
  infer_instance

/-- Each rational-time spacetime marginal is the actual heat transition. -/
theorem backwardHeatDenseTrajectory_map_eval (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a ≤ b) (r : DenseTime) :
    (backwardHeatDenseTrajectory hK hg hab).map (fun path => path r) =
      backwardHeatTransition hK hg (DenseTime.castOrderEmbedding r) := by
  let : StandardBorelSpace M := manifold_standardBorel (I := I)
  let : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  exact SubMarkovKernelSemigroup.IsConservative.denseTimeTrajectory_map_eval
    (backwardHeatSemigroup hK hg) (backwardHeatSemigroup_isConservative hK hg)
    DenseTime.enumeration DenseTime.castOrderEmbedding.toEmbedding r

/-- The spatial endpoint law is exactly the conjugate heat probability
at the time selected by the stopped clock. -/
theorem backwardHeatDenseTrajectory_spatial_law (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a ≤ b) (r : DenseTime)
    (z : Icc a b × M) :
    (backwardHeatDenseTrajectory hK hg hab z).map (fun path => (path r).2) =
      conjugateKernelMeasure g K z.1 z.2 (backwardClock (DenseTime.castOrderEmbedding r) z.1) := by
  have he := congrArg (fun κ : Kernel (Icc a b × M) (Icc a b × M) => κ z)
    (backwardHeatDenseTrajectory_map_eval hK hg hab r)
  rw [Kernel.map_apply _ (measurable_pi_apply r)] at he
  have hmap := congrArg (fun μ : Measure (Icc a b × M) => μ.map Prod.snd) he
  rw [Measure.map_map measurable_snd (measurable_pi_apply r),
    backwardHeatTransition_apply, Measure.map_map measurable_snd measurable_prodMk_left] at hmap
  simpa only [Function.comp_def, Measure.map_id'] using hmap

/-- The two-time law is the earlier elapsed-time transition followed by
the transition over the intervening elapsed time. -/
theorem backwardHeatDenseTrajectory_map_pair (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a ≤ b)
    {r s : DenseTime} (hrs : r < s) :
    (backwardHeatDenseTrajectory hK hg hab).map (fun path => (path r, path s)) =
      backwardHeatTransition hK hg (DenseTime.castOrderEmbedding r) ⊗ₖ
        Kernel.prodMkLeft (Icc a b × M) (backwardHeatTransition hK hg
          (DenseTime.castOrderEmbedding s - DenseTime.castOrderEmbedding r)) := by
  let : StandardBorelSpace M := manifold_standardBorel (I := I)
  let : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  exact SubMarkovKernelSemigroup.IsConservative.denseTimeTrajectory_map_pair
    (backwardHeatSemigroup hK hg) (backwardHeatSemigroup_isConservative hK hg)
    DenseTime.enumeration DenseTime.castOrderEmbedding.toEmbedding
    (DenseTime.castOrderEmbedding.strictMono hrs)

end RicciFlow.Analysis.Heat.Evolving
