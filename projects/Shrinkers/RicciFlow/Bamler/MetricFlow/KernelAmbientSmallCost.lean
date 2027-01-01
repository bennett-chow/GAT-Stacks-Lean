/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelAmbientCost
/-! # Uniform small coupling cost in journal Lemma 4.6 -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
/-- For finite concentration and variance constants, the quantitative ambient cost tends to zero.
-/
theorem exists_kernel_ambient_cost_scale (H V : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ENNReal.ofReal ((H : ℝ) * δ) ^ (1 / (2 : ℝ)) + ENNReal.ofReal (3 * δ) +
        2 * (2 * (V : ℝ≥0∞)) ^ (1 / (2 : ℝ)) *
          ENNReal.ofReal δ ^ (1 / (2 : ℝ)) < ENNReal.ofReal ε := by
  let f : ℝ → ℝ≥0∞ := fun d =>
    ENNReal.ofReal ((H : ℝ) * d) ^ (1 / (2 : ℝ)) + ENNReal.ofReal (3 * d) +
      2 * (2 * (V : ℝ≥0∞)) ^ (1 / (2 : ℝ)) *
        ENNReal.ofReal d ^ (1 / (2 : ℝ))
  have hc : (2 * (2 * (V : ℝ≥0∞)) ^ (1 / (2 : ℝ))) ≠ ∞ := by finiteness
  have hf : Continuous f := by
    apply Continuous.add
    · exact (ENNReal.continuous_rpow_const.comp
        (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id))).add
        (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id))
    · exact (ENNReal.continuous_const_mul hc).comp
        (ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal)
  have hf0 : f 0 = 0 := by simp [f]
  have he : ∀ᶠ d in 𝓝 (0 : ℝ), f d < ENNReal.ofReal ε :=
    hf.continuousAt.eventually_lt_const (by rw [hf0]; exact ENNReal.ofReal_pos.mpr hε)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  let δ := min (r / 2) (1 / 2 : ℝ)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  refine ⟨δ, hδ, min_le_right _ _, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]
  exact (min_le_left _ _).trans_lt (half_lt_self hr)
end Bamler.MetricFlow
namespace Bamler.MetricFlow
/-- A positive uniform threshold controls every smaller gluing scale and is at most the target
error. -/
theorem exists_kernel_ambient_cost_threshold (H V : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ ε ∧ δ₀ ≤ 1 / 2 ∧ ∀ δ ≤ δ₀,
      ENNReal.ofReal ((H : ℝ) * δ) ^ (1 / (2 : ℝ)) + ENNReal.ofReal (3 * δ) +
        2 * (2 * (V : ℝ≥0∞)) ^ (1 / (2 : ℝ)) *
          ENNReal.ofReal δ ^ (1 / (2 : ℝ)) < ENNReal.ofReal ε := by
  obtain ⟨d, hd, hdhalf, hcost⟩ := exists_kernel_ambient_cost_scale H V hε
  refine ⟨min d ε, lt_min hd hε, min_le_right _ _, (min_le_left _ _).trans hdhalf, ?_⟩
  intro δ hδ
  have hδd := hδ.trans (min_le_left d ε)
  refine lt_of_le_of_lt (add_le_add (add_le_add ?_ ?_) ?_) hcost
  · exact ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hδd H.coe_nonneg))
      (by positivity)
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hδd (by norm_num))
  · exact mul_le_mul le_rfl
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hδd) (by positivity)) bot_le bot_le
end Bamler.MetricFlow
namespace Bamler.MetricFlow
/-- Journal Lemma 4.6: one actual metric ambient has small total cost for every admissible
terminal probability. -/
theorem exists_kernel_ambient_with_small_cost (H V : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ ε ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (s t : I) (hst : s ≤ t)
        {W : Set (F.Slice t)} (_hW : W.Nonempty) {δ : ℝ} (_hδ : 0 < δ) (_hδ₀ : δ ≤ δ₀)
        (_hgap : ∀ y₁ ∈ W, ∀ y₂ ∈ W, F.kernelTransportGap s t hst (y₁, y₂) ≤ δ),
      ∃ (Z : Type u) (_ : MetricSpace Z) (i : F.Slice s → Z) (j : F.Slice t → Z),
        Isometry i ∧ Isometry j ∧
        (∀ x y, y ∈ W → ENNReal.ofReal (dist (i x) (j y)) ≤
          wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
            (F.kernelProbability s t hst y) + ENNReal.ofReal δ) ∧
        ∀ μ : ProbabilityMeasure (F.Slice t), F.IsHConcentrated H →
          (t : ℝ) - s ≤ δ →
          metricVariance (μ : Measure (F.Slice t)) μ ≤ (V : ℝ≥0∞) →
          (μ : Measure (F.Slice t)) (Metric.thickening δ W)ᶜ ≤ ENNReal.ofReal δ →
          (∫⁻ y, ∫⁻ x, edist (i x) (j y) ∂F.kernel s t hst y
            ∂(μ : Measure (F.Slice t))) < ENNReal.ofReal ε := by
  obtain ⟨δ₀, hpos, hε₀, hhalf, hsmall⟩ := exists_kernel_ambient_cost_threshold H V hε
  refine ⟨δ₀, hpos, hε₀, ?_⟩
  intro I F s t hst W hW δ hδ hδ₀ hgap
  obtain ⟨Z, mZ, i, j, hi, hj, hc⟩ := F.exists_kernel_ambient s t hst hW hδ hgap
  refine ⟨Z, mZ, i, j, hi, hj, hc, ?_⟩
  intro μ hF htime hV hmass
  exact (F.kernel_ambient_total_cost_thickening_le hF hst μ i j hj
    (hδ₀.trans hhalf) htime hmass hV hc).trans_lt (hsmall δ hδ₀)
end Bamler.MetricFlow
