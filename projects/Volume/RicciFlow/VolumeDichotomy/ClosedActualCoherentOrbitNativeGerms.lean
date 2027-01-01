/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCalibratedCharacteristicNativeData

/-! # Native germs at the actual endpoints of a coherent regular action -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow
open scoped Topology Manifold ContDiff NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- An actual regular endpoint at the prescribed physical clock lies inside the
maximal flow interval. Its native velocity is supplied by the same time-product
metric and distinguished potential, including the zero-travel case. -/
theorem actual_coherent_endpoint_has_native_characteristic
    {I : Set ℝ} (S : MetricFlowPair.{u} I) (ord : S.times.OrdConnected)
    (past : S.times ⊆ Iio (0 : ℝ)) (A : Set S.flow.RegularChart) (n : ℕ)
    (dim : n = 4) (c : S.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn n)) (W : ℝ) :
    let X := CoveredRegularSpacetime S.flow A n
    let J := coveredSpacetimeModel n
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    let F := coveredDistinguishedPotential S ord A n W
    ∀ (G : SmoothRiemannianMetric J X) (_ : CoveredSpacetime.HasTimeProductMetric G),
      let Z := CoveredSpacetime.characteristic G F
      ∀ (x y : X) (t : ℝ) (_ : CoveredSpacetime.clock y = t)
        (_ : y = maximalIntegralCurve Z x (t-CoveredSpacetime.clock x)),
        t-CoveredSpacetime.clock x ∈ maximalIntegralCurveInterval Z x ∧
        HasOriginalNativeCharacteristicAt S ord 4 W
          (fun r => (CoveredRegularSpacetime.nativePoint
            (maximalIntegralCurve Z x (r-CoveredSpacetime.clock x))).val) t := by
  intro X J F G prod Z x y t clock endpoint
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  obtain ⟨smooth,unit,field⟩ := covered_time_product_characteristic_native_data
    S ord past A n c W G prod
  have alive : t-CoveredSpacetime.clock x ∈ maximalIntegralCurveInterval Z x := by
    by_contra missing
    have same : y = x := endpoint.trans (maximalIntegralCurve_eq_of_not_mem missing)
    have time : t = CoveredSpacetime.clock x :=
      clock.symm.trans (congrArg CoveredSpacetime.clock same)
    exact missing ((sub_eq_zero.mpr time).symm ▸
      zero_mem_maximalIntegralCurveInterval ((smooth.of_le (by simp)) x))
  refine ⟨alive,?_⟩
  have native := covered_maximal_characteristic_native_germ_at_surviving_time S ord past c A n W
    Z smooth unit field x t alive
  simpa only [dim] using native

end RicciFlow.VolumeDichotomy
