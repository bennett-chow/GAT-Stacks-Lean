/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairDistanceWithin
import RicciFlow.Bamler.MetricFlow.CorrespondenceSymmetry
import RicciFlow.Bamler.MetricFlow.CorrespondenceTriangle

/-!
# Symmetry and triangle inequality within a correspondence of metric-flow pairs

These are the actual-pair frontends to the comparison constructions proving
Bamler compactness Proposition 5.12 (journal numbering).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
universe u v w
namespace Bamler.MetricFlowPair
variable {ι : Type w} {I : ι → Set ℝ} (P : ∀ i, MetricFlowPair.{u} (I i)) {A : Set ℝ}
  (C : MetricFlow.Correspondence.{u, v} (fun i => (P i).flow) A) (i j k : ι) (J : Set ℝ)
/-- Reversing the two actual pairs preserves their within-correspondence distance. -/
theorem fDistanceWithin_comm :
    fDistanceWithin P C i j J = fDistanceWithin P C j i J :=
  MetricFlow.Correspondence.fDistanceWithin_comm
/-- The within-correspondence triangle inequality for three actual metric-flow pairs. -/
theorem fDistanceWithin_triangle :
    fDistanceWithin P C i k J ≤ fDistanceWithin P C i j J + fDistanceWithin P C j k J :=
  MetricFlow.Correspondence.fDistanceWithin_triangle
end Bamler.MetricFlowPair
