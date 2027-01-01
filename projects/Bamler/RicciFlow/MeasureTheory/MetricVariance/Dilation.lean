/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance

/-!
# Independent-pair variance under a dilation

A measurable map that multiplies every distance by `c` multiplies the independent-pair
variance by `c²`, including infinite values.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace MeasureTheory

/-- A pushforward by a map multiplying distances by `c` multiplies independent-pair variance
by `c²`, including infinite values. -/
theorem metricVariance_map_of_edist_eq {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ ν : Measure X) [SFinite ν] {f : X → Y} (hf : Measurable f) {c : ℝ≥0}
    (hc : ∀ x y, edist (f x) (f y) = c * edist x y) :
    metricVariance (μ.map f) (ν.map f) = (c : ℝ≥0∞) ^ 2 * metricVariance μ ν := by
  unfold metricVariance
  have hX : Measurable fun x : X => ∫⁻ y, edist x y ^ 2 ∂ν :=
    (measurable_edist.pow_const 2).lintegral_prod_right' (f := fun p : X × X => edist p.1 p.2 ^ 2)
  rw [lintegral_map (by fun_prop) hf, ← lintegral_const_mul _ hX]
  congr 1
  funext x
  rw [lintegral_map (by fun_prop) hf, ← lintegral_const_mul _ (by fun_prop)]
  simp only [hc, mul_pow]

end MeasureTheory
