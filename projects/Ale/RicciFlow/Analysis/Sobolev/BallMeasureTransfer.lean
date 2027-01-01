/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ConvexMean
import DifferentialGeometry.Analysis.Integration.Integral.MeanSquareDeviation

/-! # Transferring the actual Euclidean ball inequality through a map

Two-sided bounds on the pushforward measure replace chart injectivity. The
source Poincare estimate is proved by the imported Euclidean theorem, rather
than supplied as a hypothesis. The differential in the comparison is the
actual derivative of the pullback function.
-/

noncomputable section
open Set MeasureTheory
namespace DifferentialGeometry.Analysis.Sobolev
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Actual ball-to-base variance transfer. The constants in the measure and
derivative bounds remain explicit, and the target need not carry a topology. -/
theorem integral_norm_sub_average_sq_le_of_ball_pushforward
    {M : Type*} [MeasurableSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    {F : E → M} {c : E} {r : ℝ}
    (hF : AEMeasurable F (volume.restrict (Metric.ball c r)))
    {A B L : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hlower : ENNReal.ofReal A • μ ≤ Measure.map F (volume.restrict (Metric.ball c r)))
    (hupper : Measure.map F (volume.restrict (Metric.ball c r)) ≤ ENNReal.ofReal B • μ)
    {f : M → ℝ} (hf : MemLp f 2 μ) (hu : ContDiff ℝ 1 (f ∘ F))
    {q : M → ℝ} (hq : Integrable q μ) (hqnonneg : ∀ y, 0 ≤ q y)
    (hderiv : ∀ x ∈ Metric.ball c r, ‖fderiv ℝ (f ∘ F) x‖ ^ 2 ≤ L * q (F x)) :
    (∫ y, ‖f y - ⨍ z, f z ∂μ‖ ^ 2 ∂μ) ≤
      ((2 : ℝ) ^ (d + 1) * r ^ 2 * L * B / A) * ∫ y, q y ∂μ := by
  let ν := volume.restrict (Metric.ball c r)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let m := ⨍ x, (f ∘ F) x ∂ν
  let C := (2 : ℝ) ^ (d + 1) * r ^ 2
  have hC : 0 ≤ C := by positivity
  have hfmap : MemLp f 2 (Measure.map F ν) :=
    (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hupper
  have hsqmap : Integrable (fun y => ‖f y - m‖ ^ 2) (Measure.map F ν) :=
    (hfmap.sub (memLp_const m)).norm.integrable_sq
  have hlow := integral_mono_measure hlower
    (Filter.Eventually.of_forall fun y => sq_nonneg ‖f y - m‖) hsqmap
  rw [integral_smul_measure, ENNReal.toReal_ofReal hA.le, smul_eq_mul,
    integral_map hF hsqmap.aestronglyMeasurable] at hlow
  have hqB : Integrable q (ENNReal.ofReal B • μ) := hq.smul_measure ENNReal.ofReal_ne_top
  have hqmap : Integrable q (Measure.map F ν) := hqB.mono_measure hupper
  have hqpull : Integrable (fun x => q (F x)) ν :=
    (integrable_map_measure hqmap.aestronglyMeasurable hF).mp hqmap
  have hhigh := integral_mono_measure hupper (Filter.Eventually.of_forall hqnonneg) hqB
  rw [integral_map hF hqmap.aestronglyMeasurable, integral_smul_measure,
    ENNReal.toReal_ofReal hB, smul_eq_mul] at hhigh
  have hgrad : Integrable (fun x => ‖fderiv ℝ (f ∘ F) x‖ ^ 2) ν :=
    ((hu.continuous_fderiv (by norm_num)).norm.pow 2).continuousOn.integrableOn_of_subset_isCompact
      (isCompact_closedBall c r) measurableSet_ball Metric.ball_subset_closedBall
      measure_ball_lt_top.ne
  have hgradle : (∫ x, ‖fderiv ℝ (f ∘ F) x‖ ^ 2 ∂ν) ≤ L * ∫ x, q (F x) ∂ν := by
    rw [← integral_const_mul]
    apply integral_mono_ae hgrad (hqpull.const_mul L)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hderiv x hx
  have hp := integral_norm_sub_average_sq_ball_le hu c r
  have hmean := integral_norm_sub_average_sq_le_integral_norm_sub_sq hf m
  have htotal : A * (∫ y, ‖f y - ⨍ z, f z ∂μ‖ ^ 2 ∂μ) ≤
      C * (L * (B * ∫ y, q y ∂μ)) := by
    calc
      _ ≤ A * ∫ y, ‖f y - m‖ ^ 2 ∂μ := mul_le_mul_of_nonneg_left hmean hA.le
      _ ≤ ∫ x, ‖(f ∘ F) x - m‖ ^ 2 ∂ν := hlow
      _ ≤ C * ∫ x, ‖fderiv ℝ (f ∘ F) x‖ ^ 2 ∂ν := hp
      _ ≤ C * (L * ∫ x, q (F x) ∂ν) := mul_le_mul_of_nonneg_left hgradle hC
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhigh hL) hC
  apply (mul_le_mul_iff_right₀ hA).mp
  apply htotal.trans_eq
  dsimp only [C]
  field_simp

end DifferentialGeometry.Analysis.Sobolev
