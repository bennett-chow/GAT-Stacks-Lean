/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.NearbySlices
/-! # Nearby-slice models with actual extended canonical cost -/
universe u
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow
/-- Uniform nearby-slice comparison retaining the actual extended canonical cost. -/
theorem exists_nearby_slice_canonical_cost (H V : NNReal)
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
        ∃ e : Metric.CommonEmbedding (F.Slice s) (F.Slice t),
          (∫⁻ y, ∫⁻ x, edist (e.left x) (e.right y) ∂F.kernel s t hst y
            ∂(μ.probability t : Measure (F.Slice t))) ≤ ENNReal.ofReal (ε * r) := by
  obtain ⟨δ,hδ,h⟩ := exists_nearby_slice_comparison H V b hε
  refine ⟨δ,hδ,?_⟩
  intro I F hF μ s t hst r hr hmass htime hvar hmean
  obtain ⟨W,hWc,hWne,hWmass,hWgap,e,he,hq,hint,heq,hle,hgw,hcost⟩ :=
    h F hF μ s t hst hr hmass htime hvar hmean
  refine ⟨e,?_⟩
  have hm : Measurable (fun p : F.Slice s × F.Slice t =>
      edist (e.left p.1) (e.right p.2)) :=
    measurable_edist.comp ((e.isometry_left.continuous.measurable.comp measurable_fst).prodMk
      (e.isometry_right.continuous.measurable.comp measurable_snd))
  rw [← μ.lintegral_backwardCoupling F s t hst _ hm]
  have hid := ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun p => dist_nonneg (x := e.left p.1) (y := e.right p.2))
  simp only [← edist_dist] at hid
  rw [← hid,heq]
  exact ENNReal.ofReal_le_ofReal hle
end Bamler.MetricFlow
