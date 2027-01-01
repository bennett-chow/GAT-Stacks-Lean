/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.BackwardCoupling
import RicciFlow.Bamler.MetricFlow.KernelAmbientSmallCost
/-! # Finite ambient coupling costs and the real integral formula -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Finite nonnegative ambient cost proves integrability, the real coupling formula, and its real
upper bound. -/
theorem ConjugateHeatFlow.ambient_cost_real_of_lintegral_le
    (F : MetricFlow I) (μ : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t)
    {Z : Type*} [MetricSpace Z] (i : F.Slice s → Z) (j : F.Slice t → Z)
    (hi : Isometry i) (hj : Isometry j) {ε : ℝ} (hε : 0 ≤ ε)
    (hcost : (∫⁻ y, ∫⁻ x, edist (i x) (j y) ∂F.kernel s t hst y
      ∂(μ.probability t : Measure (F.Slice t))) ≤ ENNReal.ofReal ε) :
    Integrable (fun p : F.Slice s × F.Slice t => dist (i p.1) (j p.2))
      (μ.backwardCoupling F s t hst) ∧
    (∫ p, dist (i p.1) (j p.2) ∂μ.backwardCoupling F s t hst) =
      ∫ y, ∫ x, dist (i x) (j y) ∂F.kernel s t hst y
        ∂(μ.probability t : Measure (F.Slice t)) ∧
    (∫ y, ∫ x, dist (i x) (j y) ∂F.kernel s t hst y
        ∂(μ.probability t : Measure (F.Slice t))) ≤ ε := by
  have hcont : Continuous (fun p : F.Slice s × F.Slice t => dist (i p.1) (j p.2)) :=
    (hi.continuous.comp continuous_fst).dist (hj.continuous.comp continuous_snd)
  have hm : Measurable (fun p : F.Slice s × F.Slice t => edist (i p.1) (j p.2)) := by
    simpa only [edist_dist, Function.comp_def] using
      ENNReal.measurable_ofReal.comp hcont.measurable
  have hc : (∫⁻ p, edist (i p.1) (j p.2) ∂μ.backwardCoupling F s t hst) ≤
      ENNReal.ofReal ε := by
    rw [μ.lintegral_backwardCoupling F s t hst _ hm]
    exact hcost
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc
  have hint : Integrable (fun p : F.Slice s × F.Slice t => dist (i p.1) (j p.2))
      (μ.backwardCoupling F s t hst) := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, ← edist_dist] using
      lt_top_iff_ne_top.mpr hfin
  have heq := μ.integral_backwardCoupling F s t hst _ hint
  refine ⟨hint, heq, ?_⟩
  rw [← heq, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => dist_nonneg) hcont.aestronglyMeasurable]
  simp_rw [← edist_dist]
  exact (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr hc |>.trans_eq
    (ENNReal.toReal_ofReal hε)
end Bamler.MetricFlow

namespace Bamler.MetricFlow
/-- The full small-cost conclusion of journal Lemma 4.6, with actual coupling,
integrability, both cross-distance comparisons, and the real Fubini identity. -/
theorem exists_kernel_ambient_conjugate_cost (H V : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ ε ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (_hF : F.IsHConcentrated H)
        (s t : I) (hst : s ≤ t) {W : Set (F.Slice t)} (_hW : W.Nonempty)
        {δ : ℝ} (_hδ : 0 < δ) (_hδ₀ : δ ≤ δ₀)
        (_hgap : ∀ y₁ ∈ W, ∀ y₂ ∈ W, F.kernelTransportGap s t hst (y₁, y₂) ≤ δ),
      ∃ (Z : Type u) (_ : MetricSpace Z) (i : F.Slice s → Z) (j : F.Slice t → Z),
        Isometry i ∧ Isometry j ∧
        (∀ x y, y ∈ W →
          ENNReal.ofReal (dist (i x) (j y)) ≤
            wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
              (F.kernelProbability s t hst y) + ENNReal.ofReal ε ∧
          wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
              (F.kernelProbability s t hst y) + ENNReal.ofReal ε ≤
            metricVariance (Measure.dirac x) (F.kernel s t hst y) ^ (1 / (2 : ℝ)) +
              ENNReal.ofReal ε) ∧
        ∀ μ : F.ConjugateHeatFlow, (t : ℝ) - s ≤ δ →
          metricVariance (μ.probability t : Measure (F.Slice t)) (μ.probability t) ≤
            (V : ℝ≥0∞) →
          (μ.probability t : Measure (F.Slice t)) (Metric.thickening δ W)ᶜ ≤
            ENNReal.ofReal δ →
          (μ.backwardCoupling F s t hst).IsCoupling
            (μ.probability s : Measure (F.Slice s)) (μ.probability t) ∧
          Integrable (fun p : F.Slice s × F.Slice t => dist (i p.1) (j p.2))
            (μ.backwardCoupling F s t hst) ∧
          (∫ p, dist (i p.1) (j p.2) ∂μ.backwardCoupling F s t hst) =
            ∫ y, ∫ x, dist (i x) (j y) ∂F.kernel s t hst y
              ∂(μ.probability t : Measure (F.Slice t)) ∧
          (∫ y, ∫ x, dist (i x) (j y) ∂F.kernel s t hst y
            ∂(μ.probability t : Measure (F.Slice t))) ≤ ε := by
  obtain ⟨δ₀, hpos, hε₀, hproduce⟩ := exists_kernel_ambient_with_small_cost.{u} H V hε
  refine ⟨δ₀, hpos, hε₀, ?_⟩
  intro I F hF s t hst W hW δ hδ hδ₀ hgap
  obtain ⟨Z, mZ, i, j, hi, hj, hc, hcost⟩ := hproduce F s t hst hW hδ hδ₀ hgap
  refine ⟨Z, mZ, i, j, hi, hj, ?_, ?_⟩
  · intro x y hy
    refine ⟨(hc x y hy).trans (add_le_add le_rfl
      (ENNReal.ofReal_le_ofReal (hδ₀.trans hε₀))), ?_⟩
    exact add_le_add (wassersteinOnePrimal_le_metricVariance_rpow_half
      (Measure.dirac x).toProbabilityMeasure (F.kernelProbability s t hst y)) le_rfl
  · intro μ htime hV hmass
    exact ⟨μ.backwardCoupling_isCoupling F s t hst,
      μ.ambient_cost_real_of_lintegral_le F s t hst i j hi hj hε.le
        (hcost (μ.probability t) hF htime hV hmass).le⟩
end Bamler.MetricFlow
