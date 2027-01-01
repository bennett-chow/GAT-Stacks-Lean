/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Lower semicontinuity of nonnegative integral costs

An unbounded continuous nonnegative function defines a lower-semicontinuous
extended integral on probability measures with their weak topology.
-/

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory.ProbabilityMeasure

/-- Weak lower semicontinuity of an extended nonnegative continuous cost. -/
theorem lowerSemicontinuous_lintegral_ofReal
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {f : X → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure X =>
      ∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X)) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro c
  apply isSeqClosed_iff_isClosed.mp
  intro μs μ hmem hμ
  have h := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    hf h0 (fun G hG => le_liminf_measure_open_of_tendsto hμ hG)
  exact h.trans (liminf_le_of_frequently_le (Eventually.of_forall hmem).frequently)

end MeasureTheory.ProbabilityMeasure
