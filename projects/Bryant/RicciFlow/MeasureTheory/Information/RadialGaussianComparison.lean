/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # Gaussian partition bounds from comparison of centered metric balls -/
noncomputable section
open Set Filter Metric MeasureTheory Real
open scoped ENNReal
namespace MeasureTheory.Measure
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem gaussian_superlevel {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (p : X) :
    {x : X | t < exp (-(dist x p)^2 / a)} = ball p (sqrt (-(a * log t))) := by
  ext x
  rw [mem_ofPred_eq, mem_ball, Real.lt_sqrt dist_nonneg, ← log_lt_log_iff ht (exp_pos _),
    log_exp, lt_div_iff₀ ha]
  constructor <;> intro h <;> linarith only [h, mul_comm a (log t)]

/-- A comparison of all centered open balls up to a single radius bounds every
Gaussian partition on that window, uniformly in its variance. -/
theorem lintegral_gaussian_ball_le (μ : Measure X) (ν : Measure Y) (p : X) (q : Y)
    {R a : ℝ} (ha : 0 < a) (c : ℝ≥0∞)
    (hball : ∀ r ≤ R, μ (ball p r) ≤ c * ν (ball q r)) :
    (∫⁻ x in ball p R, ENNReal.ofReal (exp (-(dist x p)^2 / a)) ∂μ) ≤
      c * ∫⁻ y, ENNReal.ofReal (exp (-(dist y q)^2 / a)) ∂ν := by
  have h (x : X) : 0 ≤ exp (-(dist x p)^2 / a) := (exp_pos _).le
  have h' (y : Y) : 0 ≤ exp (-(dist y q)^2 / a) := (exp_pos _).le
  have hm : Measurable (fun t : ℝ => ν {y : Y | t < exp (-(dist y q)^2 / a)}) :=
    Antitone.measurable (fun _ _ hab => measure_mono (fun _ hz => hab.trans_lt hz))
  rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall h) (by fun_prop),
    lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall h') (by fun_prop),
    ← lintegral_const_mul c hm]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  rw [gaussian_superlevel ha ht p, gaussian_superlevel ha ht q,
    restrict_apply isOpen_ball.measurableSet]
  let r := sqrt (-(a * log t))
  have hi : ball p r ∩ ball p R = ball p (min r R) := by ext z; simp [lt_min_iff]
  rw [hi]
  exact (hball _ (min_le_right ..)).trans
    (mul_le_mul_right (measure_mono (ball_subset_ball (min_le_left r R))) c)

end MeasureTheory.Measure
