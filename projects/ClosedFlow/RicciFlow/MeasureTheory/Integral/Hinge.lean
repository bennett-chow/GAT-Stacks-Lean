/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrable hinges and their exact measurable threshold-set identity

Arbitrary finite measure spaces, including atomic ones.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped ENNReal

namespace MeasureTheory

/-- An integrable real random variable has an integrable hinge at every threshold. -/
theorem integrable_hinge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ} (hq : Integrable q μ) (t : ℝ) : Integrable (fun x => max (q x - t) 0) μ :=
  (hq.sub (integrable_const t)).sup (integrable_const 0)

/-- The hinge is exactly the threshold-set integral, with no nonatomicity assumption. -/
theorem integral_hinge_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ} (hm : Measurable q) (hq : Integrable q μ) (t : ℝ) :
    (∫ x, max (q x - t) 0 ∂μ) = (∫ x in {x | t < q x}, q x ∂μ) - t * μ.real {x | t < q x} := by
  have hs : MeasurableSet {x | t < q x} := measurableSet_lt measurable_const hm
  have he : (fun x => max (q x - t) 0) = {x | t < q x}.indicator (fun x => q x - t) := by
    funext x
    by_cases hx : t < q x
    · simp only [indicator_of_mem (show x ∈ {y | t < q y} from hx),
        max_eq_left (sub_nonneg.mpr hx.le)]
    · simp only [indicator_of_notMem (show x ∉ {y | t < q y} from hx),
        max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))]
  rw [he,integral_indicator hs,integral_sub hq.integrableOn (integrable_const t),integral_const]
  simp only [Measure.real,Measure.restrict_apply_univ,smul_eq_mul,mul_comm]

end MeasureTheory
