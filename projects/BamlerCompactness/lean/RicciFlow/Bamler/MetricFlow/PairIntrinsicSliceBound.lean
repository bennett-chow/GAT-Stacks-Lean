/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairIntrinsicDistance
import RicciFlow.Bamler.MetricFlow.CorrespondenceSliceBounds
/-! # Retained slice distance bounds the intrinsic distance
Every actual comparison retains J, so its same-time slice bound survives
both infima. This is a useful necessary condition for zero intrinsic distance.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal
universe u
namespace Bamler.MetricFlowPair
variable {I : Set ℝ}
/-- At any actual common slice time retained in J, the Gromov--Wasserstein
distance of the distinguished probabilities is bounded by intrinsic F-distance. -/
theorem gromovWassersteinOne_le_fDistance (P Q : MetricFlowPair.{u} I) (J : Set ℝ)
    (t : (P.times ∩ Q.times : Set ℝ)) (ht : (t : ℝ) ∈ J) :
    gromovWassersteinOne (P.conjugate.probability ⟨t, t.2.1⟩)
      (Q.conjugate.probability ⟨t, t.2.2⟩) ≤ fDistance P Q J := by
  apply le_fDistance
  intro C _hC
  exact MetricFlow.Correspondence.le_fDistanceWithin
    (fun _ B => B.gromovWassersteinOne_le ⟨t, B.retained ht⟩)
end Bamler.MetricFlowPair
