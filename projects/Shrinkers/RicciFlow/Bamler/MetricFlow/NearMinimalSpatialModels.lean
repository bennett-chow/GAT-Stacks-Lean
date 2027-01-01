/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Order.ENNRealNearMinimum
import RicciFlow.Bamler.MetricFlow.NearbyCanonicalCost
/-! # One actual spatial model family before all accuracies -/
universe u
open MeasureTheory Set
open scoped ENNReal
namespace Bamler.MetricFlow
/-- One actual model for every strictly ordered pair, chosen before every
accuracy test, is within the square root of the time gap of EVERY competitor. -/
theorem exists_near_minimal_spatial_models {I : Set ℝ} (F : MetricFlow.{u} I)
    (μ : F.ConjugateHeatFlow) :
    ∃ e : ∀ (s t : I) (_ : s < t), Metric.CommonEmbedding (F.Slice s) (F.Slice t),
      ∀ (s t : I) (hst : s < t) (f : Metric.CommonEmbedding (F.Slice s) (F.Slice t)),
        (∫⁻ y, ∫⁻ x, edist ((e s t hst).left x) ((e s t hst).right y)
          ∂F.kernel s t hst.le y ∂(μ.probability t : Measure (F.Slice t))) ≤
        (∫⁻ y, ∫⁻ x, edist (f.left x) (f.right y)
          ∂F.kernel s t hst.le y ∂(μ.probability t : Measure (F.Slice t))) +
            ENNReal.ofReal (Real.sqrt ((t : ℝ) - s)) := by
  have hex (s t : I) (hst : s < t) :
      ∃ e : Metric.CommonEmbedding (F.Slice s) (F.Slice t),
        ∀ f : Metric.CommonEmbedding (F.Slice s) (F.Slice t),
          (∫⁻ y, ∫⁻ x, edist (e.left x) (e.right y)
            ∂F.kernel s t hst.le y ∂(μ.probability t : Measure (F.Slice t))) ≤
          (∫⁻ y, ∫⁻ x, edist (f.left x) (f.right y)
            ∂F.kernel s t hst.le y ∂(μ.probability t : Measure (F.Slice t))) +
              ENNReal.ofReal (Real.sqrt ((t : ℝ) - s)) := by
    let : Nonempty (Metric.CommonEmbedding (F.Slice s) (F.Slice t)) :=
      Metric.CommonEmbedding.nonempty
    exact ENNReal.exists_forall_le_add_of_pos _ (ENNReal.ofReal_pos.mpr
      (Real.sqrt_pos.mpr (sub_pos.mpr hst)))
  choose e he using hex
  exact ⟨e,he⟩
end Bamler.MetricFlow
