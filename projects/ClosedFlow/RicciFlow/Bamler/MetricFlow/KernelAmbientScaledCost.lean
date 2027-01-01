/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelAmbientCost
/-! # The ambient coupling-cost bound at arbitrary spatial scale -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace ENNReal
/-- A square spatial scaling pulls out of an extended nonnegative square root. -/
theorem rpow_half_mul_sq (a r : ℝ≥0∞) :
    (a * r ^ 2) ^ (1 / (2 : ℝ)) = a ^ (1 / (2 : ℝ)) * r := by
  rw [mul_rpow_of_nonneg _ _ (by positivity), ← rpow_natCast_mul]
  norm_num
end ENNReal

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Parabolic time and variance bounds scale the good-set ambient cost linearly in space. -/
theorem kernel_ambient_total_cost_scaled_le (F : MetricFlow I) {H V : ℝ≥0}
    (hF : F.IsHConcentrated H) {s t : I} (hst : s ≤ t)
    (μ : ProbabilityMeasure (F.Slice t)) {Z : Type*} [MetricSpace Z]
    (i : F.Slice s → Z) (j : F.Slice t → Z) (hj : Isometry j)
    {W : Set (F.Slice t)} (hW : MeasurableSet W)
    {η r : ℝ} (hη : 0 ≤ η) (hηhalf : η ≤ 1 / 2) (hr : 0 ≤ r)
    (htime : (t : ℝ) - s ≤ η * r ^ 2)
    (hmass : (μ : Measure (F.Slice t)) Wᶜ ≤ ENNReal.ofReal η)
    (hV : metricVariance (μ : Measure (F.Slice t)) μ ≤ ENNReal.ofReal ((V : ℝ) * r ^ 2))
    (hc : ∀ x y, y ∈ W → ENNReal.ofReal (dist (i x) (j y)) ≤
      wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
        (F.kernelProbability s t hst y) + ENNReal.ofReal (η * r)) :
    (∫⁻ y, ∫⁻ x, edist (i x) (j y) ∂F.kernel s t hst y ∂(μ : Measure (F.Slice t))) ≤
      (ENNReal.ofReal ((H : ℝ) * η) ^ (1 / (2 : ℝ)) + ENNReal.ofReal (3 * η) +
        2 * (2 * (V : ℝ≥0∞)) ^ (1 / (2 : ℝ)) *
          ENNReal.ofReal η ^ (1 / (2 : ℝ))) * ENNReal.ofReal r := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≤ (μ : Measure (F.Slice t)) W :=
    half_le_measure_of_compl_le_half _ hW
      (hmass.trans (by simpa using ENNReal.ofReal_le_ofReal hηhalf))
  have hb := F.kernel_ambient_total_cost_le_of_half_mass hF hst μ i j hj hW hhalf hV
    (fun x y hy => by simpa only [edist_dist] using hc x y hy)
  have hroot : ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) ^ (1 / (2 : ℝ)) ≤
      ENNReal.ofReal ((H : ℝ) * η) ^ (1 / (2 : ℝ)) * ENNReal.ofReal r := by
    calc
      _ ≤ ENNReal.ofReal (((H : ℝ) * η) * r ^ 2) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
          (by nlinarith [mul_le_mul_of_nonneg_left htime H.coe_nonneg])) (by positivity)
      _ = _ := by
        rw [ENNReal.ofReal_mul (mul_nonneg H.coe_nonneg hη), ENNReal.ofReal_pow hr,
          ENNReal.rpow_half_mul_sq]
  have hvarroot : (2 * ENNReal.ofReal ((V : ℝ) * r ^ 2)) ^ (1 / (2 : ℝ)) =
      (2 * (V : ℝ≥0∞)) ^ (1 / (2 : ℝ)) * ENNReal.ofReal r := by
    rw [ENNReal.ofReal_mul V.coe_nonneg, ENNReal.ofReal_pow hr, ← mul_assoc,
      ENNReal.ofReal_coe_nnreal, ENNReal.rpow_half_mul_sq]
  calc
    _ ≤ _ := hb
    _ ≤ (ENNReal.ofReal ((H : ℝ) * η) ^ (1 / (2 : ℝ)) * ENNReal.ofReal r) +
        ENNReal.ofReal (η * r) +
        2 * ((2 * (V : ℝ≥0∞)) ^ (1 / (2 : ℝ)) * ENNReal.ofReal r) *
          ENNReal.ofReal η ^ (1 / (2 : ℝ)) := by
      rw [hvarroot]
      exact add_le_add (add_le_add hroot le_rfl)
        (mul_le_mul le_rfl (ENNReal.rpow_le_rpow hmass (by positivity)) bot_le bot_le)
    _ ≤ (ENNReal.ofReal ((H : ℝ) * η) ^ (1 / (2 : ℝ)) * ENNReal.ofReal r) +
        ENNReal.ofReal (3 * η * r) +
        2 * ((2 * (V : ℝ≥0∞)) ^ (1 / (2 : ℝ)) * ENNReal.ofReal r) *
          ENNReal.ofReal η ^ (1 / (2 : ℝ)) := by
      exact add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (by linarith) hr))) le_rfl
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 3 * η), add_mul, add_mul]
      ac_rfl
end Bamler.MetricFlow
