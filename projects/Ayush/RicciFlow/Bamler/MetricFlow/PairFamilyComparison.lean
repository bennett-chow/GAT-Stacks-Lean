/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairIntrinsicDistance
/-! # Intrinsic bound from an arbitrary binary pair family -/
open Set Filter TopologicalSpace MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace Bamler.MetricFlowPair
universe u v
/-- Any actual comparison for a binary family bounds the intrinsic distance
between its two original pairs, without a syntactic binaryFamily requirement. -/
theorem fDistance_le_of_family_comparison {I J : Set ℝ}
    (P : Bool → MetricFlowPair.{u} I)
    (C : MetricFlow.Correspondence.{u, v} (fun b => (P b).flow) I) {r : ℝ}
    (D : C.AdmissibleComparison false true (P false).conjugate (P true).conjugate J r) :
    fDistance (P false) (P true) J ≤ ENNReal.ofReal r := by
  let R (Q : Bool → MetricFlowPair.{u} I) : Prop :=
    ∀ C : MetricFlow.Correspondence.{u, v} (fun b => (Q b).flow) I,
      C.AdmissibleComparison false true (Q false).conjugate (Q true).conjugate J r →
      fDistance (Q false) (Q true) J ≤ ENNReal.ofReal r
  have h : R (binaryFamily (P false) (P true)) :=
    fun C D => fDistance_le_of_comparison (P false) (P true) J C D
  have heq : P = binaryFamily (P false) (P true) := by
    funext b
    cases b <;> rfl
  exact (Eq.mpr (congrArg R heq) h) C D
end Bamler.MetricFlowPair
