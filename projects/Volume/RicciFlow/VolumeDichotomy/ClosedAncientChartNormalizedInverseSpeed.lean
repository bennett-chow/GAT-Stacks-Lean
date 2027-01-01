/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAncientChartNormalizedProductMetric
import RicciFlow.VolumeDichotomy.ClosedCharacteristicNormalizedProductBox
import RicciFlow.VolumeDichotomy.ClosedCharacteristicNormalizedSpatialInverse

/-! # Spatial speed of the actual inverse normalized native chart -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry RicciFlow.VolumeDichotomy
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.SpacetimeChart
universe u
variable {I : Set ℝ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}

/-- One closed physical time-space box has the universal metric bounds.
The box is chosen before tangent directions and smoothing accuracy. -/
theorem exists_normalized_characteristic_product_box
    (φ : SpacetimeChart I X time) (p : φ.interiorTimeDomain × φ.Carrier) :
    let Φ := normalizedProductPartialChart φ.interiorTimeDomain (φ.metric p.1) p.1 p.2
    ∃ ε : ℝ, 0 < ε ∧
      ∀ q ∈ Icc ((Φ p).1-ε) ((Φ p).1+ε) ×ˢ Metric.closedBall (Φ p).2 ε,
        ∃ hq : q ∈ Φ.target,
          ∀ v : ℝ × EuclideanSpace ℝ
              (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)))),
            ‖v‖/2 ≤ Real.sqrt ((characteristicPartialImageMetric Φ
              (φ.characteristicProductMetric 1 (by norm_num))).inner ⟨q,hq⟩ v v) ∧
            Real.sqrt ((characteristicPartialImageMetric Φ
              (φ.characteristicProductMetric 1 (by norm_num))).inner ⟨q,hq⟩ v v) ≤ 2*‖v‖ := by
  intro Φ
  let z : characteristicMetricImageDomain Φ :=
    ⟨Φ p,Φ.map_source' (normalizedProductPartialChart_mem_source
      φ.interiorTimeDomain (φ.metric p.1) p.1 p.2)⟩
  exact exists_product_box_in_open_subtype_neighborhood
    (characteristicMetricImageDomain Φ) z _
    (φ.eventually_normalized_characteristic_product_metric p)

/-- The original physical spatial speed is controlled by the full inverse
product speed. The nonnegative clock term is dropped, so no assertion about
an inverse differential's clock component is needed. -/
theorem eventually_normalized_characteristic_inverse_spatial_speed
    (φ : SpacetimeChart I X time) (p : φ.interiorTimeDomain × φ.Carrier) :
    let Φ := normalizedProductPartialChart φ.interiorTimeDomain (φ.metric p.1) p.1 p.2
    ∀ᶠ z in 𝓝 (⟨Φ p,Φ.map_source' (normalizedProductPartialChart_mem_source
      φ.interiorTimeDomain (φ.metric p.1) p.1 p.2)⟩ : characteristicMetricImageDomain Φ),
      ∀ v : ℝ × EuclideanSpace ℝ
          (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)))),
        let q := Φ.symm z.val
        let D := mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ
          (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)))))
          ((𝓘(ℝ)).prod (𝓡 φ.dim)) Φ.symm z.val v
        Real.sqrt ((φ.metric q.1).inner q.2 D.2 D.2) ≤ 2*‖v‖ := by
  intro Φ
  filter_upwards [φ.eventually_normalized_characteristic_product_metric p] with z hz v
  intro q D
  have inverse := characteristicPartialImageMetric_inverse_ambient_norm_bound Φ
    (φ.characteristicProductMetric 1 (by norm_num)) z.val z.property
    (fun w => (hz w).2) v
  calc
    _ ≤ Real.sqrt ((φ.characteristicProductMetric 1 (by norm_num)).inner q D D) := by
      apply Real.sqrt_le_sqrt
      rw [characteristicProductMetric_inner]
      nlinarith only [sq_nonneg D.1]
    _ ≤ 2*‖v‖ := inverse

/-- The same factor two bounds the time-independent inverse spatial chart in
the original physical metric at each image time. -/
theorem eventually_normalized_spatial_inverse_speed
    (φ : SpacetimeChart I X time) (p : φ.interiorTimeDomain × φ.Carrier)
    (ψ : EuclideanSpace ℝ
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)))) → φ.Carrier)
    (same : ψ = fun y => (extChartAt (𝓡 φ.dim) p.2).symm
      ((DifferentialGeometry.Geometry.Metric.metricChartEuclideanEquiv
        (φ.metric p.1) p.2).symm y)) :
    let V := EuclideanSpace ℝ
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))))
    let Φ := normalizedProductPartialChart φ.interiorTimeDomain (φ.metric p.1) p.1 p.2
    ∀ᶠ z in 𝓝 (⟨Φ p,Φ.map_source' (normalizedProductPartialChart_mem_source
      φ.interiorTimeDomain (φ.metric p.1) p.1 p.2)⟩ : characteristicMetricImageDomain Φ),
      ∀ w : V,
        Real.sqrt ((φ.metric z.val.1).inner (ψ z.val.2)
          (mfderiv 𝓘(ℝ, V) (𝓡 φ.dim) ψ z.val.2 w : EuclideanSpace ℝ (Fin φ.dim))
          (mfderiv 𝓘(ℝ, V) (𝓡 φ.dim) ψ z.val.2 w : EuclideanSpace ℝ (Fin φ.dim))) ≤
            2*‖w‖ := by
  intro V Φ
  filter_upwards [φ.eventually_normalized_characteristic_inverse_spatial_speed p]
    with z hz w
  have bound := hz (0,w)
  have derivative :
      (mfderiv 𝓘(ℝ, V) (𝓡 φ.dim) ψ z.val.2 w : EuclideanSpace ℝ (Fin φ.dim)) =
        (mfderiv 𝓘(ℝ, ℝ × V) ((𝓘(ℝ)).prod (𝓡 φ.dim)) Φ.symm z.val
          (0,w) : ℝ × EuclideanSpace ℝ (Fin φ.dim)).2 := by
    calc
      _ = (mfderiv 𝓘(ℝ, V) (𝓡 φ.dim)
          (fun y => (extChartAt (𝓡 φ.dim) p.2).symm
            ((DifferentialGeometry.Geometry.Metric.metricChartEuclideanEquiv
              (φ.metric p.1) p.2).symm y)) z.val.2 w :
                EuclideanSpace ℝ (Fin φ.dim)) :=
        congrArg (fun f : V → φ.Carrier =>
          (mfderiv 𝓘(ℝ, V) (𝓡 φ.dim) f z.val.2 w : EuclideanSpace ℝ (Fin φ.dim))) same
      _ = _ := normalizedProductPartialChart_spatial_inverse_differential
        φ.interiorTimeDomain (φ.metric p.1) p.1 p.2 z.val z.property w
  have point : (Φ.symm z.val).2 = ψ z.val.2 :=
    (normalizedProductPartialChart_symm_snd
      φ.interiorTimeDomain (φ.metric p.1) p.1 p.2 z.val).trans (congrFun same z.val.2).symm
  have clock := normalizedProductPartialChart_inverse_clock
    φ.interiorTimeDomain (φ.metric p.1) p.1 p.2 z.val z.property
  change Real.sqrt ((φ.metric ((Φ.symm z.val).1 : ℝ)).inner (Φ.symm z.val).2
    (mfderiv 𝓘(ℝ, ℝ × V) ((𝓘(ℝ)).prod (𝓡 φ.dim)) Φ.symm z.val
      (0,w) : ℝ × EuclideanSpace ℝ (Fin φ.dim)).2
    (mfderiv 𝓘(ℝ, ℝ × V) ((𝓘(ℝ)).prod (𝓡 φ.dim)) Φ.symm z.val
      (0,w) : ℝ × EuclideanSpace ℝ (Fin φ.dim)).2) ≤ 2*‖((0,w) : ℝ × V)‖ at bound
  rw [clock,point,← derivative] at bound
  simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg w)] using bound
end RicciFlow.Geometry.SpacetimeChart
