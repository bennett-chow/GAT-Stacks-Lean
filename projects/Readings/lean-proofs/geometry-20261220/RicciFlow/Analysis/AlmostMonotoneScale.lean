/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.AlmostMonotone
import RicciFlow.Analysis.AlmostMonotoneCost

/-! # Limit and scale cost from a one-sided derivative bound

Let `Y ≥ 0` be differentiable on `(a, ∞)` and right continuous at `a`, with
`Y' ≤ e - d · P/T²` there, where `d > 0`, `e` is integrable on `(a, ∞)` and `P ≥ 0` is
measurable. Then `Y` has a nonnegative limit at `∞`, and `P/T²` is integrable on `(a, ∞)`.

This packages `tendsto_of_hasDerivAt_le_integrable` (the limit, since `Y' ≤ e`) and
`integrableOn_of_hasDerivAt_le_sub` (the cost, with `q = d · P/T²`). No sign condition on `a`
is needed: `P/T² ≥ 0` also at `T = 0`, where Lean's division gives `0`.

Motivation: on the volume dichotomy page, in the paragraph after (3.4), `Y = Z_F/T`, `P = Z_P`,
`a = 4` and `e` the two error terms give a finite limit of `Z_F/T` and
`∫₄^∞ Z_P(T) T⁻² dT < ∞`.
-/

namespace RicciFlow.Analysis

open MeasureTheory Set Filter Topology

/-- If `Y ≥ 0` on `(a, ∞)`, right continuous at `a`, and `Y' ≤ e - d · P/T²` with `d > 0`,
`e` integrable and `P ≥ 0` measurable, then `Y` has a nonnegative limit at `∞` and `P/T²` is
integrable on `(a, ∞)`. -/
theorem tendsto_and_integrableOn_div_sq {Y Y' e P : ℝ → ℝ} {a d : ℝ}
    (hd0 : 0 < d) (hd : ∀ T ∈ Ioi a, HasDerivAt Y (Y' T) T)
    (hc : ContinuousWithinAt Y (Ici a) a)
    (hle : ∀ T ∈ Ioi a, Y' T ≤ e T - d * (P T / T ^ 2))
    (he : IntegrableOn e (Ioi a)) (hP : Measurable P) (hP0 : ∀ T ∈ Ioi a, 0 ≤ P T)
    (hY0 : ∀ T ∈ Ioi a, 0 ≤ Y T) :
    (∃ L, 0 ≤ L ∧ Tendsto Y atTop (𝓝 L)) ∧ IntegrableOn (fun T => P T / T ^ 2) (Ioi a) := by
  have hq0 : ∀ T ∈ Ioi a, 0 ≤ d * (P T / T ^ 2) := fun T hT =>
    mul_nonneg hd0.le (div_nonneg (hP0 T hT) (sq_nonneg T))
  have hb : BddBelow (Y '' Ioi a) := ⟨0, by rintro _ ⟨T, hT, rfl⟩; exact hY0 T hT⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨L, hL⟩ := tendsto_of_hasDerivAt_le_integrable hd
      (fun T hT => (hle T hT).trans (sub_le_self _ (hq0 T hT))) he hb
    refine ⟨L, ge_of_tendsto hL ?_, hL⟩
    filter_upwards [eventually_gt_atTop a] with T hT
    exact hY0 T hT
  · have hq := integrableOn_of_hasDerivAt_le_sub hd hc hle he
      (measurable_const.mul (hP.div (measurable_id.pow_const 2))) hq0 hb
    refine IntegrableOn.congr_fun (hq.const_mul d⁻¹) (fun T _ => ?_) measurableSet_Ioi
    simp only [← mul_assoc, inv_mul_cancel₀ hd0.ne', one_mul]

end RicciFlow.Analysis
