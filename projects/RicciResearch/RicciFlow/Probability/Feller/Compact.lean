/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.MarkovProcess.Feller.Semigroup
import Mathlib.Topology.ContinuousMap.Compact
/-!
# A compact-space criterion for the Feller property

Joint continuity of every continuous-test kernel action supplies both
preservation of continuous functions and uniform-norm continuity in time.
-/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ZeroAtInfty
namespace RicciFlow.Probability.MarkovProcess.SubMarkovKernelSemigroup
variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [CompactSpace α]

/-- On a compact state space, jointly continuous actions on continuous
real tests make the kernel semigroup Feller. -/
theorem isFeller_of_continuous_kernelIntegral (P : SubMarkovKernelSemigroup α)
    (hP : ∀ f : C(α, ℝ), Continuous (fun p : ℝ≥0 × α => kernelIntegral (P p.1) f p.2)) :
    P.IsFellerKernelSemigroup := by
  have hC0 : P.MapsC0 := by
    intro t f
    refine ⟨(hP f.toContinuousMap).comp (continuous_const.prodMk continuous_id), ?_⟩
    simp only [cocompact_eq_bot, tendsto_bot]
  refine ⟨hC0, fun f => ?_⟩
  apply ZeroAtInftyContinuousMap.isometry_toBCF.isEmbedding.continuous_iff.mpr
  let F : ℝ≥0 → C(α, ℝ) := fun t => (P.c0Operator hC0 t f).toContinuousMap
  have hF : Continuous F :=
    ContinuousMap.continuous_of_continuous_uncurry F (hP f.toContinuousMap)
  exact (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact α ℝ).uniformContinuous.continuous
    |>.comp hF

end RicciFlow.Probability.MarkovProcess.SubMarkovKernelSemigroup
