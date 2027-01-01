/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Count
import Mathlib.MeasureTheory.Measure.Doubling

/-! Hyperbolic relative-volume comparison gives the canonical uniform local doubling class. -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

/-- The sharp hyperbolic relative-volume estimate gives a uniform local
doubling constant, independently of the center and absolute mass normalization. -/
theorem isUnifLocDoublingMeasure_of_hyperbolic_comparison
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (μ : Measure Y) (d : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (hcomp : ∀ x : Y, ∀ r s : ℝ, 0 < r → r ≤ s →
      μ (closedBall x s) ≤
        ENNReal.ofReal (hyperbolicRadialVolume q d s / hyperbolicRadialVolume q d r) *
          μ (closedBall x r)) : IsUnifLocDoublingMeasure μ := by
  let C : ℝ := Real.exp (q * (d : ℝ)) * 4 ^ (d + 1)
  refine ⟨⟨C.toNNReal, ?_⟩⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr x
  have hrr : r ≤ 2 * r := by linarith [hr.1]
  have hratio : hyperbolicRadialVolume q d (2 * r) / hyperbolicRadialVolume q d r ≤ C := by
    apply (div_le_iff₀ (hyperbolicRadialVolume_pos hq hr.1)).mpr
    have hh := hyperbolicRadialVolume_ratio_le d hq hr.1 hrr
    have heq : (2 * r) / (r / 2) = 4 := by field_simp [hr.1.ne']; ring
    rw [heq] at hh
    apply hh.trans
    have hexp : Real.exp (q * (d : ℝ) * (2 * r)) ≤ Real.exp (q * (d : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hqd : 0 ≤ q * (d : ℝ) := mul_nonneg hq (Nat.cast_nonneg d)
      nlinarith [hr.2]
    dsimp [C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hexp (by positivity)) (hyperbolicRadialVolume_pos hq hr.1).le
  apply (hcomp x r (2 * r) hr.1 hrr).trans
  apply mul_le_mul' ?_ le_rfl
  rw [ENNReal.ofNNReal_toNNReal]
  exact ENNReal.ofReal_le_ofReal hratio
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
