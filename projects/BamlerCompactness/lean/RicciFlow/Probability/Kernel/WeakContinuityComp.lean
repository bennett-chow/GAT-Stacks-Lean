/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Weak continuity of composed Markov kernels

If both factors of a composition of Markov kernels have weakly continuous rows, so does the
composition: a bounded continuous test integrated against the outer kernel is again bounded
continuous, and the composed integral is its integral against the inner kernel. This complements
`Kernel.ofContinuousProbability` (`Probability/Kernel/WeakContinuity.lean`), which turns a weakly
continuous family of rows into a Markov kernel.
-/

open MeasureTheory
open scoped BoundedContinuousFunction

namespace ProbabilityTheory.Kernel

/-- The composition of two Markov kernels with weakly continuous rows has weakly continuous
rows. -/
theorem continuous_comp_toProbabilityMeasure {X Y Z : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (κ : Kernel Y Z) [IsMarkovKernel κ] (η : Kernel X Y) [IsMarkovKernel η]
    (hκ : Continuous fun y => (κ y).toProbabilityMeasure)
    (hη : Continuous fun x => (η x).toProbabilityMeasure) :
    Continuous fun x => ((κ ∘ₖ η) x).toProbabilityMeasure := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  let g : Y →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun y => ∫ z, f z ∂κ y,
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hκ⟩
    (2 * ‖f‖) (by
      intro a b
      exact (dist_le_norm_add_norm _ _).trans (by
        have ha := f.norm_integral_le_norm (κ a)
        have hb := f.norm_integral_le_norm (κ b)
        exact (add_le_add ha hb).trans_eq (two_mul ‖f‖).symm))
  have h : (fun x => ∫ z, f z ∂(((κ ∘ₖ η) x).toProbabilityMeasure : Measure Z)) =
      fun x => ∫ y, g y ∂((η x).toProbabilityMeasure : Measure Y) := by
    funext x
    change (∫ z, f z ∂(κ ∘ₖ η) x) = ∫ y, (∫ z, f z ∂κ y) ∂η x
    exact Kernel.integral_comp (f.integrable _)
  rw [h]
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp hη

end ProbabilityTheory.Kernel
