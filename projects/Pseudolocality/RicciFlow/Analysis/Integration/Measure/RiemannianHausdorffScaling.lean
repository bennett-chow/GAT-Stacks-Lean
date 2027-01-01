/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianHausdorff
import RicciFlow.Analysis.Integration.Measure.HausdorffScaling
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

/-!
# Actual Riemannian Hausdorff measure under constant metric scaling

The emetric structures below retain the original manifold topology. The exact
Riemannian distance scaling, not an assumed hypersurface integration formula,
supplies the Hausdorff measure and boundary area factors.
-/
set_option autoImplicit false
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Analysis.Integration.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private abbrev metricEMetric (g : SmoothRiemannianMetric I M) : EMetricSpace M :=
  letI : IsManifold I 1 M := IsManifold.of_le (by simp : 1 ≤ (∞ : WithTop ℕ∞))
  letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  letI : T3Space M := inferInstance
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  EMetricSpace.ofRiemannianMetric I M

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem metricEMetric_edist (g : SmoothRiemannianMetric I M) (x y : M) :
    @edist M (metricEMetric g).toPseudoEMetricSpace.toEDist x y =
      riemannianEDistOf g x y := by
  let : IsManifold I 1 M := IsManifold.of_le (by simp : 1 ≤ (∞ : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  change Manifold.riemannianEDist I x y = riemannianEDistOf g x y
  exact (riemannianEDistOf_eq_riemannianEDist g
    (DifferentialGeometry.Geometry.Riemannian.isMetricNorm_of_riemannianBundle g) x y).symm

/-- Constant metric scaling gives the exact d-dimensional normalized Hausdorff
measure factor on every set, without a finiteness or regularity assumption. -/
theorem riemannianHausdorffMeasure_scaleMetric (g : SmoothRiemannianMetric I M)
    (c : ℝ) (hc : 0 < c) (d : ℕ) (S : Set M) :
    riemannianHausdorffMeasure (scaleMetric c hc g) d S =
      ENNReal.ofReal (Real.sqrt c) ^ d * riemannianHausdorffMeasure g d S := by
  let k : ℝ≥0 := ⟨Real.sqrt c, Real.sqrt_nonneg c⟩
  have hk : 0 < k := Real.sqrt_pos.mpr hc
  have hkcoe : (k : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt c) :=
    ENNReal.ofReal_coe_nnreal.symm
  have h := @euclideanHausdorffMeasure_image_of_edist_mul M M
    (metricEMetric g) (metricEMetric (scaleMetric c hc g))
    (borel M) ⟨rfl⟩ (borel M) ⟨rfl⟩ id k hk (by
      intro x y
      rw [metricEMetric_edist, metricEMetric_edist, hkcoe]
      exact edistOf_scale c hc g x y) d S
  simpa only [image_id, hkcoe, riemannianHausdorffMeasure, metricEMetric] using h

/-- The actual boundary area scales by sqrt(c) to the codimension-one power. -/
theorem boundaryArea_scaleMetric (g : SmoothRiemannianMetric I M)
    (c : ℝ) (hc : 0 < c) (Ω : Set M) :
    boundaryArea (scaleMetric c hc g) Ω =
      ENNReal.ofReal (Real.sqrt c) ^ (Module.finrank ℝ E - 1) * boundaryArea g Ω :=
  riemannianHausdorffMeasure_scaleMetric g c hc _ (frontier Ω)

end RicciFlow.Analysis.Integration.Measure
