/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairComparisonGluing
/-! # Triangle inequality for intrinsic F-distance
Actual correspondence gluing and comparison composition give the bound before
taking either infimum. Infinite values require no finite-moment assumptions.
-/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
universe u v v'
namespace Bamler.MetricFlowPair
variable {I : Set ℝ} (P Q R : MetricFlowPair.{u} I) (J : Set ℝ)
private theorem le_within_add_within (C : BinaryCorrespondence.{u, v} P Q)
    (D : BinaryCorrespondence.{u, v'} Q R) :
    fDistance P R J ≤ C.fDistanceWithin false true P.conjugate Q.conjugate J +
      D.fDistanceWithin false true Q.conjugate R.conjugate J := by
  simp only [MetricFlow.Correspondence.fDistanceWithin, ENNReal.iInf_add, ENNReal.add_iInf]
  apply le_iInf
  intro r₂
  apply le_iInf
  rintro ⟨B₂⟩
  apply le_iInf
  intro r₁
  apply le_iInf
  rintro ⟨B₁⟩
  obtain ⟨E, B, _hE⟩ := exists_composite_comparison P Q R C D B₁ B₂
  exact (fDistance_le_of_comparison P R J E B).trans_eq
    (ENNReal.ofReal_add B₁.positive.le B₂.positive.le)

/-- The intrinsic extended distance satisfies the triangle inequality for
actual metric-flow pairs, including infinite distances and arbitrary retained sets. -/
theorem fDistance_triangle : fDistance P R J ≤ fDistance P Q J + fDistance Q R J := by
  simp only [fDistance, ENNReal.iInf_add, ENNReal.add_iInf]
  apply le_iInf
  intro D
  apply le_iInf
  intro _hD
  apply le_iInf
  intro C
  apply le_iInf
  intro _hC
  exact le_within_add_within P Q R J C D
end Bamler.MetricFlowPair
