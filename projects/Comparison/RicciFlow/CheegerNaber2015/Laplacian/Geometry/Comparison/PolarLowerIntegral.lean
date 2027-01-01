/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.HalfSegmentIntegral


/-! Polar-coordinate upper bounds for arbitrary nonnegative lower integrands. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff _root_.Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Geometry.Curvature Geometry.Riemannian.Exponential
open Geometry.Riemannian.Geodesic Geometry.Riemannian.CovariantDerivativeAlong
open Geometry.Riemannian.Variation Integral.Measure

section
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The polar-coordinate upper bound for an arbitrary nonnegative function.
It needs no measurability assumption on the integrand. -/
theorem lintegral_le_normalPolar
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (e : M → ℝ≥0∞) :
    (∫⁻ y, e y ∂riemannianVolumeMeasure I M g) ≤
      ∫⁻ u : Metric.sphere (0 : E) 1,
        ∫⁻ t in normalPolarRayDomain g hEnorm p u,
          e (normalPolarMap g hEnorm p (u, t)) *
            ENNReal.ofReal (normalPolarJacobian g hEnorm p t u)
          ∂(volume : Measure ℝ)
        ∂(volume : Measure E).toSphere := by
  let D := normalPolarDomain g hEnorm p
  let j : Metric.sphere (0 : E) 1 × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (normalPolarJacobian g hEnorm p z.2 z.1)
  have hj : Measurable (D.indicator j) :=
    (normalPolarJacobian_measurable g hEnorm p).indicator
      (measurableSet_normalPolarDomain g hEnorm p)
  rw [riemannianVolumeMeasure_eq_map_normalPolarMap g hEnorm p]
  calc
    _ ≤ ∫⁻ z, e (normalPolarMap g hEnorm p z) ∂normalPolarJacobianMeasure g hEnorm p :=
      lintegral_map_le e (normalPolarMap_measurable g hEnorm p).aemeasurable
    _ ≤ ∫⁻ z, D.indicator j z * e (normalPolarMap g hEnorm p z)
        ∂((volume : Measure E).toSphere.prod (volume : Measure ℝ)) :=
      lintegral_withDensity_le_lintegral_mul _ hj _
    _ ≤ ∫⁻ u : Metric.sphere (0 : E) 1,
        ∫⁻ t : ℝ, D.indicator j (u, t) * e (normalPolarMap g hEnorm p (u, t))
          ∂(volume : Measure ℝ) ∂(volume : Measure E).toSphere :=
      lintegral_prod_le _
    _ = _ := by
      apply lintegral_congr
      intro u
      rw [← lintegral_indicator (measurableSet_normalPolarRayDomain g hEnorm p u)]
      apply lintegral_congr
      intro t
      by_cases ht : t ∈ normalPolarRayDomain g hEnorm p u
      · have hD : (u, t) ∈ D := ht
        rw [Set.indicator_of_mem hD, Set.indicator_of_mem ht]
        exact mul_comm _ _
      · have hD : (u, t) ∉ D := ht
        rw [Set.indicator_of_notMem hD, Set.indicator_of_notMem ht, zero_mul]

/-- Actual ball lower integrals are bounded by the corresponding normal polar
integral even when the integrand is not measurable. -/
theorem lintegral_ball_le_normalPolar
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (R : ℝ) (e : M → ℝ≥0∞) :
    (∫⁻ y in {y : M | riemannianEDist I p y < ENNReal.ofReal R},
      e y ∂riemannianVolumeMeasure I M g) ≤
      ∫⁻ u : Metric.sphere (0 : E) 1,
        ∫⁻ t in normalPolarRayDomain g hEnorm p u ∩ Iio R,
          e (normalPolarMap g hEnorm p (u, t)) *
            ENNReal.ofReal (normalPolarJacobian g hEnorm p t u)
          ∂(volume : Measure ℝ)
        ∂(volume : Measure E).toSphere := by
  let B : Set M := {y : M | riemannianEDist I p y < ENNReal.ofReal R}
  have hdist : Continuous (fun y : M => riemannianEDist I p y) :=
    (continuous_riemannianEDist_to (I := I) p).congr (fun _ => Manifold.riemannianEDist_comm)
  have hB : MeasurableSet B := (isOpen_lt hdist continuous_const).measurableSet
  have hpolar := lintegral_le_normalPolar g hEnorm p (B.indicator e)
  rw [lintegral_indicator hB] at hpolar
  apply hpolar.trans_eq
  apply lintegral_congr
  intro u
  rw [inter_comm, ← setLIntegral_indicator measurableSet_Iio]
  apply setLIntegral_congr_fun (measurableSet_normalPolarRayDomain g hEnorm p u)
  intro t ht
  have hmem : normalPolarMap g hEnorm p (u, t) ∈ B ↔ t ∈ Iio R := by
    change riemannianEDist I p (normalPolarMap g hEnorm p (u, t)) < ENNReal.ofReal R ↔ t < R
    rw [normalPolarMap, riemannianEDist_normalPolar_eq_of_mem_rayDomain g hEnorm p u ht]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1.le
  by_cases htR : t ∈ Iio R
  · change B.indicator e (normalPolarMap g hEnorm p (u, t)) * _ = _
    rw [Set.indicator_of_mem (hmem.mpr htR), Set.indicator_of_mem htR]
  · change B.indicator e (normalPolarMap g hEnorm p (u, t)) * _ = _
    rw [Set.indicator_of_notMem (fun h => htR (hmem.mp h)),
      Set.indicator_of_notMem htR, zero_mul]

end
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
