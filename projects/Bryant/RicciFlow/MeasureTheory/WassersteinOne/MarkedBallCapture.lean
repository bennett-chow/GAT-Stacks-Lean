/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceMassCompactness

/-! # Transporting high probability to a nearby chart center in another slice -/
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace MeasureTheory.ProbabilityMeasure
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [BorelSpace X] [BorelSpace Y] [BorelSpace Z]

/-- A true high-mass ball at a limiting center yields a quantitative high-mass ball
on an approximating sheet. The two centers need only be close in a common correspondence. -/
theorem ball_mass_le_of_close_embeddings (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (e : X → Z) (f : Y → Z) (he : Isometry e) (hf : Isometry f) (x : X) (y : Y)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (hc : dist (e x) (f y) ≤ r)
    (hW : wassersteinOnePrimal (ν.map f) (μ.map e) ≤ ENNReal.ofReal (r * δ)) :
    μ.toMeasure.real (ball x r) ≤ ν.toMeasure.real (ball y (3 * r)) + δ := by
  let m := μ.map e
  let n := ν.map f
  have hbase := measure_ball_le_measure_ball_add_wassersteinOnePrimal m n (e x) hr
  have habs : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have herr : (ENNReal.ofReal r)⁻¹ * wassersteinOnePrimal n m ≤ ENNReal.ofReal δ := by
    apply (mul_le_mul_of_nonneg_left hW bot_le).trans
    rw [ENNReal.ofReal_mul hr.le,← mul_assoc,ENNReal.inv_mul_cancel habs ENNReal.ofReal_ne_top,
      one_mul]
  have hsub : ball (e x) (2*r) ⊆ ball (f y) (3*r) := by
    intro p hp
    exact (dist_triangle p (e x) (f y)).trans_lt (by linarith [(mem_ball.mp hp)])
  have h := hbase.trans (add_le_add (measure_mono (μ := n.toMeasure) hsub) herr)
  have hx : m.toMeasure (ball (e x) r) = μ.toMeasure (ball x r) := by
    rw [show m.toMeasure = μ.toMeasure.map e from rfl, Measure.map_apply he.continuous.measurable
      measurableSet_ball, he.preimage_ball]
  have hy : n.toMeasure (ball (f y) (3*r)) = ν.toMeasure (ball y (3*r)) := by
    rw [show n.toMeasure = ν.toMeasure.map f from rfl, Measure.map_apply hf.continuous.measurable
      measurableSet_ball, hf.preimage_ball]
  rw [hx,hy] at h
  simpa only [measureReal_def,
    ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ] using
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩) h

end MeasureTheory.ProbabilityMeasure
