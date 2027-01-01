/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceDistance
import RicciFlow.Bamler.MetricFlow.Pair
/-! # Within-correspondence distance for actual metric flow pairs -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
universe u v w
namespace Bamler.MetricFlowPair
/-- The extended distance between two selected metric flow pairs in an indexed
correspondence (journal Definition5.5). It retains their actual probabilities
and all designated times; no temporal measurability of couplings is imposed. -/
noncomputable def fDistanceWithin {ι : Type w} {I : ι → Set ℝ}
    (P : ∀ i, MetricFlowPair.{u} (I i)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun i => (P i).flow) A)
    (i j : ι) (J : Set ℝ) : ℝ≥0∞ :=
  C.fDistanceWithin i j (P i).conjugate (P j).conjugate J
/-- An actual comparison of the distinguished probability flows bounds their
metric flow pair distance within the given correspondence. -/
theorem fDistanceWithin_le_of_comparison {ι : Type w} {I : ι → Set ℝ}
    (P : ∀ i, MetricFlowPair.{u} (I i)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun i => (P i).flow) A)
    (i j : ι) (J : Set ℝ) {r : ℝ}
    (D : C.AdmissibleComparison i j (P i).conjugate (P j).conjugate J r) :
    fDistanceWithin P C i j J ≤ ENNReal.ofReal r :=
  MetricFlow.Correspondence.fDistanceWithin_le_of_comparison D
end Bamler.MetricFlowPair
