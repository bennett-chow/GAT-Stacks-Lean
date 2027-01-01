/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Tactic

/-! Measurable fixed-radius ball oscillations with moving centers. -/
noncomputable section
open Set Metric MeasureTheory
namespace MeasureTheory

/-- For measurable scalar data, the mean absolute oscillation over a fixed
closed ball is a measurable function of its center. The normalization is the
actual ball measure, including the standard zero-mass convention. -/
theorem measurable_average_closedBall_abs_sub
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [SFinite μ]
    {f : X → ℝ} (hf : Measurable f) (R : ℝ) :
    Measurable (fun z => ⨍ y in closedBall z R, |f y - f z| ∂μ) := by
  let D : Set (X × X) := {p | dist p.2 p.1 ≤ R}
  have hD : MeasurableSet D :=
    measurableSet_le (measurable_snd.dist measurable_fst) measurable_const
  have hmass : Measurable (fun z : X => μ (closedBall z R)) := by
    simpa only [D] using!
      (measurable_measure_prodMk_left hD (ν := μ))
  have habs : Measurable (fun p : X × X => |f p.2 - f p.1|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply, Function.comp_apply] using
      ((hf.comp measurable_snd).sub (hf.comp measurable_fst)).norm
  have hfun : StronglyMeasurable (D.indicator fun p : X × X => |f p.2 - f p.1|) :=
    (habs.indicator hD).stronglyMeasurable
  have hint : Measurable (fun z => ∫ y in closedBall z R, |f y - f z| ∂μ) := by
    have hh := hfun.integral_prod_right' (ν := μ) |>.measurable
    have heq (z : X) : (fun y => D.indicator (fun p : X × X => |f p.2 - f p.1|) (z, y)) =
        (closedBall z R).indicator (fun y => |f y - f z|) := by
      rfl
    simpa only [heq, integral_indicator measurableSet_closedBall] using hh
  simpa only [setAverage_eq, smul_eq_mul, Measure.real, Pi.mul_apply, Pi.inv_apply] using!
    hmass.ennreal_toReal.inv.mul hint
end MeasureTheory
