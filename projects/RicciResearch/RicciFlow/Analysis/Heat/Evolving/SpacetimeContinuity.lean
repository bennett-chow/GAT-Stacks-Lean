/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelJointContinuity
import RicciFlow.Analysis.Heat.Evolving.SpacetimeTransition
import RicciFlow.Probability.Measure.ContinuousIntegral
import Mathlib.Topology.ContinuousMap.Compact
/-!
# Joint continuity of the stopped spacetime heat action

The conjugate probability varies weakly in both times and the source.
Currying a continuous spacetime test on the compact manifold controls its
change in the uniform norm as the deterministic clock changes.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open scoped Topology Manifold ContDiff NNReal BoundedContinuousFunction
open RicciFlow.Probability
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}

/-- Every continuous spacetime test has a jointly continuous expectation
in elapsed time and source state under the actual stopped heat transition. -/
theorem continuous_backwardHeatTransition_integral
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) (φ : Icc a b × M → ℝ) (hφ : Continuous φ) :
    Continuous (fun p : ℝ≥0 × (Icc a b × M) =>
      ∫ w, φ w ∂backwardHeatTransition hK hg p.1 p.2) := by
  let c : ℝ≥0 × (Icc a b × M) → Icc a b := fun p => backwardClock p.1 p.2.1
  have hc : Continuous c := continuous_backwardClock.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  let μ : ℝ≥0 × (Icc a b × M) → ProbabilityMeasure M := fun p =>
    conjugateKernelProbability g K hK (c p).property.1
      (backwardClock_le p.1 p.2.1) p.2.1.property.2 p.2.2
  have hμ : Continuous μ := hK.continuous_conjugateKernelProbability_joint hg hab
    (continuous_subtype_val.comp hc)
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
    (continuous_snd.comp continuous_snd)
    (fun p => ⟨(c p).property.1, backwardClock_le p.1 p.2.1, p.2.1.property.2⟩)
  let f : C(Icc a b × M, ℝ) := ⟨φ, hφ⟩
  let Φ := fun p => ContinuousMap.equivBoundedOfCompact M ℝ (f.curry (c p))
  have hΦ : Continuous Φ :=
    (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact M ℝ).uniformContinuous.continuous.comp
      (f.curry.continuous.comp hc)
  have hh := ProbabilityMeasure.continuous_integral_joint.comp (hμ.prodMk hΦ)
  convert hh using 1
  funext p
  rw [backwardHeatTransition_apply, integral_map_of_stronglyMeasurable
    measurable_prodMk_left hφ.stronglyMeasurable]
  rfl
end RicciFlow.Analysis.Heat.Evolving
