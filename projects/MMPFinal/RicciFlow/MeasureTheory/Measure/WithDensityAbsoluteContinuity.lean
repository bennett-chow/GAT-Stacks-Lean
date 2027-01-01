/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Common weights preserve absolute continuity

A common almost everywhere measurable weight preserves absolute continuity,
including its zero set. Positive scalar normalizations of a common real
weight have the same property. No lower bound on the weight is required.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace MeasureTheory.Measure.AbsolutelyContinuous
/-- A common measurable weight preserves absolute continuity, even where it vanishes. -/
theorem withDensity_common
    {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    (hac : μ ≪ ν) {F : Ω → ℝ≥0∞} (hF : AEMeasurable F ν) :
    μ.withDensity F ≪ ν.withDensity F := by
  intro s hs
  apply (withDensity_apply_eq_zero' (hF.mono_ac hac)).2
  exact hac ((withDensity_apply_eq_zero' hF).1 hs)

/-- Positive scalar normalizations of a common real weight preserve absolute continuity. -/
theorem withDensity_ofReal_div
    {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    (hac : μ ≪ ν) {F : Ω → ℝ} (hF : AEMeasurable F ν)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    μ.withDensity (fun x => ENNReal.ofReal (F x / a)) ≪
      ν.withDensity (fun x => ENNReal.ofReal (F x / b)) := by
  intro s hs
  apply (withDensity_apply_eq_zero'
    (((hF.mono_ac hac).div_const a).ennreal_ofReal)).2
  have ht := hac ((withDensity_apply_eq_zero' (hF.div_const b).ennreal_ofReal).1 hs)
  simpa only [ne_eq, ENNReal.ofReal_eq_zero, div_le_iff₀ ha,
    div_le_iff₀ hb, zero_mul] using ht
end MeasureTheory.Measure.AbsolutelyContinuous
