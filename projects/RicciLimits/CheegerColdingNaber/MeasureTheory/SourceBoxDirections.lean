/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.ApproximateBoxDirections
import CheegerColdingNaber.MeasureTheory.ThinBox

/-! Actual source averages from relative strip mass and approximation errors.
Application: CN15 published (3.107)--(3.111). -/
noncomputable section
open Set Metric Filter MeasureTheory WithLp
open scoped ENNReal NNReal Topology
namespace MeasureTheory

private theorem lintegral_le_of_ae_bound_off_set
    {M : Type*} [MeasurableSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    (f : M → ℝ≥0∞) {B : Set M} (hB : MeasurableSet B) (C E : ℝ≥0∞)
    (hbound : ∀ᵐ y ∂μ, f y ≤ C) (hgood : ∀ᵐ y ∂μ, y ∉ B → f y ≤ E) :
    (∫⁻ y, f y ∂μ) ≤ C * μ B + E := by
  classical
  have hpoint : ∀ᵐ y ∂μ, f y ≤ B.indicator (fun _ => C) y + E := by
    filter_upwards [hbound, hgood] with y hy hg
    by_cases h : y ∈ B
    · rw [indicator_of_mem h]
      exact hy.trans le_self_add
    · rw [indicator_of_notMem h, zero_add]
      exact hg h
  calc
    _ ≤ ∫⁻ y, B.indicator (fun _ => C) y + E ∂μ := lintegral_mono_ae hpoint
    _ = C * μ B + E := by
      rw [lintegral_add_left (measurable_const.indicator hB), lintegral_indicator hB,
        lintegral_const, lintegral_const, Measure.restrict_apply_univ, measure_univ, mul_one]

/-- Relative strip mass and actual approximation errors control source averages
of transverse quotients and square-root longitudinal defects. -/
theorem source_direction_average_le_of_approximation
    {M Y : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [PseudoMetricSpace Y]
    (μ : Measure M) [IsProbabilityMeasure μ] {A : Set M} (hA : ∀ᵐ y ∂μ, y ∈ A)
    (F : M → WithLp 2 (ℝ × Y)) (hF : Measurable (fun y => (F y).fst))
    (u v : M → ℝ) (V : Y → ℝ) (C B : ℝ≥0) (hV : LipschitzWith C V)
    (x : M) (hx : x ∈ A) {ε δ D : ℝ} (hε : 0 ≤ ε) (hεδ : ε < δ) (hD : 0 ≤ D)
    (hdist : ∀ y ∈ A, |dist x y - dist (F x) (F y)| ≤ ε)
    (hu : ∀ y ∈ A, |u y - (F y).fst| ≤ ε)
    (hv : ∀ y ∈ A, |v y - V (F y).snd| ≤ ε)
    (hLip : ∀ y ∈ A, |v x - v y| ≤ (B : ℝ) * dist x y)
    (htrans : ∀ y ∈ A, dist (F x).snd (F y).snd ≤ D)
    {α : ℝ≥0∞} (hstrip : μ {y | |(F y).fst - (F x).fst| ≤ δ} ≤ α) :
    (∫⁻ y, ENNReal.ofReal (|v x - v y| / dist x y) ∂μ) ≤
        (B : ℝ≥0∞) * α + ENNReal.ofReal (((C : ℝ) * D + 2 * ε) / (δ - ε)) ∧
    (∫⁻ y, ENNReal.ofReal (Real.sqrt (max 0 (1 - |u x - u y| / dist x y))) ∂μ) ≤
        α + ENNReal.ofReal (D / δ + Real.sqrt (3 * ε / (δ - ε))) := by
  let S := {y | |(F y).fst - (F x).fst| ≤ δ}
  have hS : MeasurableSet S := by
    dsimp only [S]
    simp_rw [abs_le]
    exact (measurableSet_le measurable_const (hF.sub measurable_const)).inter
      (measurableSet_le (hF.sub measurable_const) measurable_const)
  have hquot (y : M) (hy : y ∈ A) (hnot : y ∉ S) :=
    source_direction_quotients_le_of_approximation F u v V C hV x y hε hεδ hD
      (hdist y hy) (hu x hx) (hu y hy) (hv x hx) (hv y hy) (htrans y hy)
      (by
        have hnot' : ¬ |(F y).fst - (F x).fst| ≤ δ := hnot
        simpa only [abs_sub_comm (F y).fst (F x).fst] using (lt_of_not_ge hnot').le)
  constructor
  · have H := lintegral_le_of_ae_bound_off_set μ
      (fun y => ENNReal.ofReal (|v x - v y| / dist x y)) hS (B : ℝ≥0∞)
      (ENNReal.ofReal (((C : ℝ) * D + 2 * ε) / (δ - ε))) (by
        filter_upwards [hA] with y hy
        rw [← ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        by_cases hxy : dist x y = 0
        · simp [hxy]
        · exact (div_le_iff₀ (lt_of_le_of_ne dist_nonneg (Ne.symm hxy))).mpr (hLip y hy)) (by
        filter_upwards [hA] with y hy
        intro hnot
        exact ENNReal.ofReal_le_ofReal (hquot y hy hnot).1)
    exact H.trans (add_le_add (mul_le_mul' le_rfl hstrip) le_rfl)
  · have H := lintegral_le_of_ae_bound_off_set μ
      (fun y => ENNReal.ofReal (Real.sqrt (max 0 (1 - |u x - u y| / dist x y)))) hS 1
      (ENNReal.ofReal (D / δ + Real.sqrt (3 * ε / (δ - ε)))) (by
        apply Filter.Eventually.of_forall
        intro y
        apply ENNReal.ofReal_le_one.mpr
        apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)).mpr
        have hnonneg := div_nonneg (abs_nonneg (u x - u y)) (dist_nonneg (x := x) (y := y))
        apply max_le (by norm_num)
        linarith) (by
        filter_upwards [hA] with y hy
        intro hnot
        exact ENNReal.ofReal_le_ofReal (hquot y hy hnot).2)
    simpa only [one_mul] using H.trans (add_le_add (mul_le_mul' le_rfl hstrip) le_rfl)
end MeasureTheory
