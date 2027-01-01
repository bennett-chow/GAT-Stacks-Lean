/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Probability integration is Lipschitz in the uniform norm.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal BoundedContinuousFunction Topology

namespace MeasureTheory.ProbabilityMeasure
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Probability integration is 1-Lipschitz in the uniform norm on bounded tests. -/
theorem lipschitzWith_integral_boundedContinuousFunction (μ : ProbabilityMeasure X) :
    LipschitzWith 1 (fun f : X →ᵇ ℝ => ∫ x, f x ∂(μ : Measure X)) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [← integral_sub (f.integrable _) (g.integrable _)]
  exact (f - g).norm_integral_le_norm _

end MeasureTheory.ProbabilityMeasure
