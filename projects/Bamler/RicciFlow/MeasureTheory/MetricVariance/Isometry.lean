/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance

/-!
# Invariance of independent-pair variance under isometric embedding
-/

open MeasureTheory Set Function TopologicalSpace Filter Metric
open scoped ENNReal Topology

universe u v

namespace MeasureTheory

/-- An isometric pushforward preserves independent-pair variance, including infinite values. -/
theorem metricVariance_map_isometry {X : Type u} {Y : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ ν : Measure X) [SFinite ν] {f : X → Y} (hf : Isometry f) :
    metricVariance (μ.map f) (ν.map f) = metricVariance μ ν := by
  unfold metricVariance
  rw [lintegral_map (by fun_prop) hf.continuous.measurable]
  congr 1
  funext x
  rw [lintegral_map (by fun_prop) hf.continuous.measurable]
  simp only [hf.edist_eq]
end MeasureTheory
