/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-!
# Open-ball mass from a first moment

The actual first moment of a compact probability controls the complement
of every positive-radius open ball. Compactness produces integrability;
no positive moment or positive ball mass is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory

namespace MeasureTheory

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- The first-moment Markov inequality for a compact probability and an open
ball. The radius is positive, while the actual first moment may vanish. -/
theorem one_sub_firstMoment_div_le_real_measure_ball
    (μ : ProbabilityMeasure X) (z : X) {R : ℝ} (hR : 0 < R) :
    1 - (∫ y, dist z y ∂(μ : Measure X)) / R ≤
      (μ : Measure X).real (Metric.ball z R) := by
  have hi : Integrable (fun y => dist z y) (μ : Measure X) :=
    (continuous_const.dist continuous_id).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hm := mul_meas_ge_le_integral_of_nonneg
    (μ := (μ : Measure X)) (Eventually.of_forall fun y => dist_nonneg (x := z) (y := y))
    hi R
  have he : {y : X | R ≤ dist z y} = (Metric.ball z R)ᶜ := by
    ext y
    simp only [mem_ofPred_eq, mem_compl_iff, Metric.mem_ball, not_lt, dist_comm]
  rw [he, probReal_compl_eq_one_sub measurableSet_ball] at hm
  have hd : 1 - (μ : Measure X).real (Metric.ball z R) ≤
      (∫ y, dist z y ∂(μ : Measure X)) / R := by
    apply (le_div_iff₀ hR).2
    simpa only [mul_comm] using hm
  linarith

end MeasureTheory
