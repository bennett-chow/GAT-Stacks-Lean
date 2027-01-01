/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairIntrinsicSeparation
import RicciFlow.Bamler.MetricFlow.PairQuotientPseudoMetric
/-! # The intrinsic extended metric on metric-flow pair classes
Zero-distance separation upgrades the existing pseudometric while retaining
its exact distance, uniformity and topology. This closes journal Theorem5.11.
-/
open Set
universe u
namespace Bamler.MetricFlowPairSpace
variable {I J : Set ℝ}
/-- Two actual quotient classes have zero intrinsic distance exactly when equal. -/
theorem fDistance_eq_zero_iff (p q : MetricFlowPairSpace.{u} I J) :
    fDistance p q = 0 ↔ p = q := by
  refine Quotient.inductionOn₂ p q ?_
  intro P Q
  exact (MetricFlowPair.fDistance_eq_zero_iff P.1 Q.1).trans
    (ofPair_eq_iff P.1 Q.1 P.2 Q.2).symm

/-- The established intrinsic distance is an extended metric on the existing quotient. -/
noncomputable instance instEMetricSpace : EMetricSpace (MetricFlowPairSpace.{u} I J) :=
  { instPseudoEMetricSpace with
    eq_of_edist_eq_zero := fun h => (fDistance_eq_zero_iff _ _).mp h }
end Bamler.MetricFlowPairSpace
