/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.Kahler.ComplexChangeOfVariables

/-!
# Pushing the weighted measure forward by the blow-up chart

Let `q : ℂ² → ℂ²`, `q(x, z) = (x, x z)`, be the standard chart of the blow-up of `ℂ²` at the
origin, let `λ` be Lebesgue measure on `ℂ² = ℝ⁴`, and let `μ = |x|² λ` be the measure with
density `|x|²`. The weight `|x|²` is the real Jacobian determinant of `q`
(`det_ℝ Dq = |det_ℂ Dq|² = |x|²`, see `RicciFlow.Kahler.det_fderiv_blowupChart`).

**Theorem.** `q_* μ = λ` as measures on all Borel sets of `ℂ²`. Equivalently, for every
measurable `g : ℂ² → [0, ∞]`,
`∫ g dλ = ∫ |x|² g(x, x z) dλ(x, z)`,
with no integrability hypothesis.

**Proof.** The argument has two separate parts.

* *Regular locus.* On `U = {x ≠ 0}` the chart is a bijection of `U` onto itself
  (`RicciFlow.Kahler.blowupChart_bijOn`). The change of variables formula for an injective
  differentiable map gives `q_*(|x|² λ|_U) = λ|_{q(U)} = λ|_U`.
* *The omitted set.* The complement `{x = 0} = {0} × ℂ` is a real 2-plane in `ℝ⁴`, so it is
  `λ`-null: its measure is `λ₂({0}) · λ₂(ℂ) = 0 · ∞ = 0`. Hence `λ|_U = λ`, and also
  `|x|² λ|_U = |x|² λ`. So nothing is lost by restricting to `U` on either side.

The chart is not injective on the omitted set: it collapses the line `{0} × ℂ` to the origin.
This is harmless only because that line carries no `μ`-mass. Without the density the statement
fails: `q_* λ ≠ λ`.

Source: Differential Geometry Stacks Project,
`/threetheorems/foundations/kahler-ricci-flow/analytic-minimal-model-program/`
`lean-klt-divisor-step.html#advance` (the model case `θ = q_*(J V)` with `J = |x|²`, including
the set over the singular locus).
-/

namespace RicciFlow.Kahler

open MeasureTheory

/-- **The exceptional line is null.** The line `{x = 0} = {0} × ℂ` in `ℂ² = ℝ⁴` has Lebesgue
measure zero: it is the product of the point `{0}` (measure `0`) and `ℂ`, and `0 · ∞ = 0`. -/
theorem volume_blowupChart_exceptional :
    (volume : Measure (ℂ × ℂ)) {p : ℂ × ℂ | p.1 = 0} = 0 := by
  have h : {p : ℂ × ℂ | p.1 = 0} = ({0} : Set ℂ) ×ˢ (Set.univ : Set ℂ) := by
    ext p; simp
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]

/-- **Pushforward of the weighted measure by the blow-up chart.** Let `μ` be Lebesgue measure on
`ℂ² = ℝ⁴` with density `|x|²` (the real Jacobian of `q`). Then the pushforward of `μ` by
`q(x, z) = (x, x z)` is Lebesgue measure, on all Borel sets including those meeting the
exceptional line. On `{x ≠ 0}` this is the change of variables formula for the bijection `q`;
the line `{x = 0}` is null on both sides (`volume_blowupChart_exceptional`). -/
theorem map_blowupChart_withDensity :
    Measure.map (fun p : ℂ × ℂ => (p.1, p.1 * p.2))
        ((volume : Measure (ℂ × ℂ)).withDensity fun p => ENNReal.ofReal (Complex.normSq p.1)) =
      (volume : Measure (ℂ × ℂ)) := by
  have hU : MeasurableSet {p : ℂ × ℂ | p.1 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).measurableSet
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hres : (volume : Measure (ℂ × ℂ)).restrict {p : ℂ × ℂ | p.1 ≠ 0} = volume := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    simpa using volume_blowupChart_exceptional
  have key := map_withDensity_abs_det_fderiv_eq_addHaar (μ := volume) hU.nullMeasurableSet
    (fun p _ => ((hasFDerivAt_blowupChart p).restrictScalars ℝ).hasFDerivWithinAt)
    blowupChart_bijOn.injOn
  rw [blowupChart_bijOn.image_eq, hres] at key
  rw [← key]
  congr 2 with p
  rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    det_restrictScalars_eq_normSq, det_blowupChartDiff, abs_of_nonneg (Complex.normSq_nonneg _)]

/-- **Change of variables by the blow-up chart for nonnegative functions.** For every measurable
`g : ℂ² → [0, ∞]`, `∫ g dλ = ∫ |x|² g(x, x z) dλ(x, z)`, where `λ` is Lebesgue measure on
`ℂ² = ℝ⁴`. No integrability is needed. The measurability of `g` is used to integrate against
the pushforward (`lintegral_map`) and against the density. -/
theorem lintegral_blowupChart (g : ℂ × ℂ → ENNReal) (hg : Measurable g) :
    ∫⁻ p, g p ∂(volume : Measure (ℂ × ℂ)) =
      ∫⁻ p, ENNReal.ofReal (Complex.normSq p.1) * g (p.1, p.1 * p.2)
        ∂(volume : Measure (ℂ × ℂ)) := by
  have hq : Measurable fun p : ℂ × ℂ => (p.1, p.1 * p.2) := by fun_prop
  conv_lhs => rw [← map_blowupChart_withDensity]
  rw [lintegral_map hg hq]
  exact lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (hg.comp hq)

end RicciFlow.Kahler
