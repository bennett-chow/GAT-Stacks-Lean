/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicNormalizedProductChart
import RicciFlow.VolumeDichotomy.ClosedCharacteristicNormalizedImageMetric
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeMetricChart

/-! # Actual native chart normalization with universal local constants -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry RicciFlow.VolumeDichotomy
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.SpacetimeChart
universe u
variable {I : Set ℝ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}

/-- Every genuine native chart admits physical-time-preserving normalized
coordinates whose full image metric has universal local norm bounds. The
neighborhood may shrink with the center; the constants never do. -/
theorem eventually_normalized_characteristic_product_metric
    (φ : SpacetimeChart I X time) (p : φ.interiorTimeDomain × φ.Carrier) :
    let Φ := normalizedProductPartialChart φ.interiorTimeDomain (φ.metric p.1) p.1 p.2
    ∀ᶠ z in 𝓝 (⟨Φ p,Φ.map_source' (normalizedProductPartialChart_mem_source
      φ.interiorTimeDomain (φ.metric p.1) p.1 p.2)⟩ : characteristicMetricImageDomain Φ),
      ∀ v : ℝ × EuclideanSpace ℝ
          (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)))),
        ‖v‖/2 ≤ Real.sqrt ((characteristicPartialImageMetric Φ
          (φ.characteristicProductMetric 1 (by norm_num))).inner z v v) ∧
        Real.sqrt ((characteristicPartialImageMetric Φ
          (φ.characteristicProductMetric 1 (by norm_num))).inner z v v) ≤ 2*‖v‖ := by
  intro Φ
  have hp : p ∈ Φ.source :=
    normalizedProductPartialChart_mem_source φ.interiorTimeDomain (φ.metric p.1) p.1 p.2
  apply characteristicPartialImageMetric_eventually_normalized_bounds
    Φ (φ.characteristicProductMetric 1 (by norm_num)) p hp
  intro v
  change ℝ × EuclideanSpace ℝ (Fin φ.dim) at v
  have center := normalizedProductPartialChart_center_quadratic_bounds
    φ.interiorTimeDomain (φ.metric p.1) p.1 p.2 v
  simpa only [characteristicProductMetric_inner,one_mul,pow_two] using center
end RicciFlow.Geometry.SpacetimeChart
