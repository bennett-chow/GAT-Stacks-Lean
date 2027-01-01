/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceSliceBounds
import RicciFlow.Bamler.MetricFlow.CorrespondenceDistance
/-! # Retained ambient slice transport bounds the within-distance -/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set
open scoped ENNReal
universe u v w
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A J : Set ℝ}
/-- At every designated embedded time, actual ambient transport of the distinguished
probabilities is bounded by the extended within-correspondence distance. -/
theorem wassersteinOnePrimal_le_fDistanceWithin_of_retained
    (C : Correspondence.{u, v} F A) (i j : ι)
    (μ : (F i).ConjugateHeatFlow) (ν : (F j).ConjugateHeatFlow)
    (t : C.commonTimes i j) (htJ : (t : ℝ) ∈ J) :
    wassersteinOnePrimal
      ((μ.probability (C.leftTime i j t)).map (C.embedding i ⟨t, t.2.1⟩))
      ((ν.probability (C.rightTime i j t)).map (C.embedding j ⟨t, t.2.2⟩)) ≤
      C.fDistanceWithin i j μ ν J := by
  apply le_fDistanceWithin
  intro r B
  exact B.wassersteinOnePrimal_le ⟨t, B.retained htJ⟩

end Bamler.MetricFlow.Correspondence
