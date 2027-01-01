/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-! # Continuous integrals with a compact spatial parameter

Joint continuity gives the integrability needed for compact-interval Fubini.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace MeasureTheory
section Compact
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Joint continuity on a compact spatial space gives finite-interval product integrability. -/
theorem integrable_Icc_prod_of_continuous {F : ℝ → X → ℝ}
    (hF : Continuous (Function.uncurry F)) (L U : ℝ) :
    Integrable (Function.uncurry F) ((volume.restrict (Icc L U)).prod μ) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)

/-- Fubini for a continuous function on a finite interval times compact space. -/
theorem integral_Icc_integral_swap_of_continuous {F : ℝ → X → ℝ}
    (hF : Continuous (Function.uncurry F)) (L U : ℝ) :
    (∫ r in Icc L U, ∫ x, F r x ∂μ) = ∫ x, (∫ r in Icc L U, F r x) ∂μ :=
  integral_integral_swap (integrable_Icc_prod_of_continuous hF L U)

omit [T2Space X] in
/-- Integrating over compact space preserves continuity in the real parameter. -/
theorem continuous_integral_of_compact {F : ℝ → X → ℝ}
    (hF : Continuous (Function.uncurry F)) : Continuous (fun r => ∫ x, F r x ∂μ) := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := μ) hF isCompact_univ

end Compact
end MeasureTheory
