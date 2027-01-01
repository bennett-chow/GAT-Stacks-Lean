/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ClosedGoodSet
import RicciFlow.Bamler.MetricFlow.KernelAmbientScaledCost
import RicciFlow.Bamler.MetricFlow.BackwardCouplingCost
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientCoupling
/-! # Quantitative comparison of nearby slices: journal Proposition 4.5 -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
/-- Choose a good-set scale and then a time scale using only the concentration constant,
the mass-distribution lower bound and the target distortion. -/
theorem exists_nearby_slice_parameters (H : ℝ≥0)
    (b : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∃ ζ : Ioo (0 : ℝ) 1, (ζ : ℝ) ≤ η ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ ζ ∧
      (δ + Real.sqrt ((H : ℝ) * δ)) / (b ζ : ℝ) ^ 2 + 8 * ζ ≤ η := by
  let z := min (η / 32) (1 / 2 : ℝ)
  have hz : 0 < z := lt_min (by positivity) (by norm_num)
  have hz1 : z < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let ζ : Ioo (0 : ℝ) 1 := ⟨z, hz, hz1⟩
  have hzη : z ≤ η / 32 := min_le_left _ _
  let f : ℝ → ℝ := fun d => (d + Real.sqrt ((H : ℝ) * d)) / (b ζ : ℝ) ^ 2
  have hf : Continuous f := by
    exact (continuous_id.add (Real.continuous_sqrt.comp
      (continuous_const.mul continuous_id))).div_const _
  have hf0 : f 0 = 0 := by simp [f]
  have he : ∀ᶠ d in 𝓝 (0 : ℝ), f d < η / 2 :=
    hf.continuousAt.eventually_lt_const (by rw [hf0]; positivity)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  let δ := min (r / 2) z
  have hδ : 0 < δ := lt_min (by positivity) hz
  have hsmall : f δ < η / 2 := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact (min_le_left _ _).trans_lt (half_lt_self hr))
  refine ⟨ζ, by change z ≤ η; linarith, δ, hδ, min_le_right _ _, ?_⟩
  change f δ + 8 * z ≤ η
  linarith
end Bamler.MetricFlow

namespace Bamler.MetricFlow
/-- Journal Proposition 4.5: uniform closeness of nearby slices, with a closed good set,
an actual complete separable ambient, the canonical coupling, finite real integral identity,
and both transport bounds, at every positive spatial scale. -/
theorem exists_nearby_slice_comparison (H V : ℝ≥0)
    (b : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (_hF : F.IsHConcentrated H)
        (μ : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t) {r : ℝ} (_hr : 0 < r),
        (∀ a : Ioo (0 : ℝ) 1, δ ≤ a →
          ENNReal.ofReal (b a) ≤ Bamler.Compactness.massDistribution (μ.probability t) r a) →
        (t : ℝ) - s ≤ δ * r ^ 2 →
        metricVariance (μ.probability t : Measure (F.Slice t)) (μ.probability t) ≤
          ENNReal.ofReal ((V : ℝ) * r ^ 2) →
        (metricMeanDistance (μ.probability t : Measure (F.Slice t))
          (μ.probability t)).toReal -
        (metricMeanDistance (μ.probability s : Measure (F.Slice s))
          (μ.probability s)).toReal ≤ δ * r →
        ∃ W : Set (F.Slice t), IsClosed W ∧ W.Nonempty ∧
          (μ.probability t : Measure (F.Slice t)) Wᶜ ≤ ENNReal.ofReal ε ∧
          (∀ y₁ ∈ W, ∀ y₂ ∈ W, 0 ≤ F.kernelTransportGap s t hst (y₁, y₂) ∧
            F.kernelTransportGap s t hst (y₁, y₂) ≤ ε * r) ∧
          ∃ e : Metric.CommonEmbedding (F.Slice s) (F.Slice t),
            (∀ x y, y ∈ W →
              ENNReal.ofReal (dist (e.left x) (e.right y)) ≤
                wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
                  (F.kernelProbability s t hst y) + ENNReal.ofReal (ε * r) ∧
              wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
                  (F.kernelProbability s t hst y) + ENNReal.ofReal (ε * r) ≤
                metricVariance (Measure.dirac x) (F.kernel s t hst y) ^ (1 / (2 : ℝ)) +
                  ENNReal.ofReal (ε * r)) ∧
            (μ.backwardCoupling F s t hst).IsCoupling
              (μ.probability s : Measure (F.Slice s)) (μ.probability t) ∧
            Integrable (fun p : F.Slice s × F.Slice t => dist (e.left p.1) (e.right p.2))
              (μ.backwardCoupling F s t hst) ∧
            (∫ p, dist (e.left p.1) (e.right p.2) ∂μ.backwardCoupling F s t hst) =
              ∫ y, ∫ x, dist (e.left x) (e.right y) ∂F.kernel s t hst y
                ∂(μ.probability t : Measure (F.Slice t)) ∧
            (∫ y, ∫ x, dist (e.left x) (e.right y) ∂F.kernel s t hst y
              ∂(μ.probability t : Measure (F.Slice t))) ≤ ε * r ∧
            gromovWassersteinOne (μ.probability s) (μ.probability t) ≤
              e.cost (μ.probability s) (μ.probability t) ∧
            e.cost (μ.probability s) (μ.probability t) ≤ ENNReal.ofReal (ε * r) := by
  obtain ⟨η, hη, hηε, hηhalf, hsmallη⟩ := exists_kernel_ambient_cost_threshold H V hε
  obtain ⟨ζ, hζη, δ, hδ, hδζ, hparameter⟩ := exists_nearby_slice_parameters H b hη
  refine ⟨δ, hδ, ?_⟩
  intro I F hF μ s t hst r hr hmass htime hV hmean
  have hfin : metricMeanDistance (μ.probability t : Measure (F.Slice t))
      (μ.probability t) ≠ ∞ :=
    metricMeanDistance_ne_top_of_metricVariance_ne_top _ _
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV)
  obtain ⟨W, hWc, hWne, hWmass, hWgap⟩ :=
    μ.exists_closed_good_set_transportGap_scaled F hF s t hst hfin ζ.property.1 ζ.property.2
      (b ζ).property.1 hδ.le hr (hmass ζ hδζ) htime hmean
  have hgap : ∀ y₁ ∈ W, ∀ y₂ ∈ W, F.kernelTransportGap s t hst (y₁, y₂) ≤ η * r :=
    fun y₁ hy₁ y₂ hy₂ => (hWgap y₁ hy₁ y₂ hy₂).trans
      (mul_le_mul_of_nonneg_right hparameter hr.le)
  obtain ⟨Z, mZ, i, j, hi, hj, hc⟩ :=
    F.exists_kernel_ambient s t hst hWne (mul_pos hη hr) hgap
  let e := Metric.CommonEmbedding.ofIsometries hi hj
  have hsmall : (∫⁻ y, ∫⁻ x, edist (e.left x) (e.right y) ∂F.kernel s t hst y
      ∂(μ.probability t : Measure (F.Slice t))) ≤ ENNReal.ofReal (ε * r) := by
    change (∫⁻ y, ∫⁻ x, edist (i x) (j y) ∂F.kernel s t hst y
      ∂(μ.probability t : Measure (F.Slice t))) ≤ ENNReal.ofReal (ε * r)
    refine (F.kernel_ambient_total_cost_scaled_le hF hst (μ.probability t) i j hj
      hWc.measurableSet hη.le hηhalf hr.le
      (htime.trans (mul_le_mul_of_nonneg_right (hδζ.trans hζη) (sq_nonneg r)))
      (hWmass.trans (ENNReal.ofReal_le_ofReal hζη)) hV hc).trans ?_
    rw [ENNReal.ofReal_mul hε.le]
    exact mul_le_mul (hsmallη η le_rfl).le le_rfl bot_le bot_le
  obtain ⟨hint, heq, hle⟩ := μ.ambient_cost_real_of_lintegral_le F s t hst
    e.left e.right e.isometry_left e.isometry_right (mul_nonneg hε.le hr.le) hsmall
  refine ⟨W, hWc, hWne, hWmass.trans (ENNReal.ofReal_le_ofReal (hζη.trans hηε)),
    fun y₁ hy₁ y₂ hy₂ => ⟨F.kernelTransportGap_nonneg s t hst (y₁, y₂),
      (hgap y₁ hy₁ y₂ hy₂).trans
        (mul_le_mul_of_nonneg_right hηε hr.le)⟩, e, ?_,
      μ.backwardCoupling_isCoupling F s t hst, hint, heq, hle,
      gromovWassersteinOne_le_cost _ _ e, ?_⟩
  · intro x y hy
    refine ⟨?_, add_le_add (wassersteinOnePrimal_le_metricVariance_rpow_half
      (Measure.dirac x).toProbabilityMeasure (F.kernelProbability s t hst y)) le_rfl⟩
    exact (hc x y hy).trans (add_le_add le_rfl
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hηε hr.le)))
  · refine (wassersteinOnePrimal_map_le_coupling_cost (μ.probability s) (μ.probability t)
      (μ.backwardCoupling_isCoupling F s t hst) e.isometry_left e.isometry_right).trans ?_
    have hm : Measurable (fun p : F.Slice s × F.Slice t =>
        edist (e.left p.1) (e.right p.2)) :=
      measurable_edist.comp
        ((e.isometry_left.continuous.measurable.comp measurable_fst).prodMk
          (e.isometry_right.continuous.measurable.comp measurable_snd))
    rw [μ.lintegral_backwardCoupling F s t hst _ hm]
    exact hsmall
end Bamler.MetricFlow
