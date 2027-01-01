/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.MetricSpace.Isometry

/-! Exact transport of local averages through the original isometric embedding. -/
noncomputable section
open Set Metric MeasureTheory

/-- The actual pushed measure has exactly the intrinsic closed-ball average.
No doubling property of the ambient measure is required. -/
theorem Isometry.setAverage_map_closedBall
    {X Z : Type*} [MetricSpace X] [CompleteSpace X] [MetricSpace Z]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z]
    {e : X → Z} (he : Isometry e) (μ : Measure X) (f : Z → ℝ) (x : X) (R : ℝ) :
    (⨍ y in closedBall (e x) R, f y ∂μ.map e) =
      ⨍ y in closedBall x R, f (e y) ∂μ := by
  have hm : (μ.map e).real (closedBall (e x) R) = μ.real (closedBall x R) := by
    rw [Measure.real, Measure.real, Measure.map_apply he.continuous.measurable
      measurableSet_closedBall, he.preimage_closedBall]
  rw [setAverage_eq, setAverage_eq, hm,
    he.isClosedEmbedding.setIntegral_map, he.preimage_closedBall]
