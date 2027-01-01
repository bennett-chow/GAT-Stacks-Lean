/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.PolarLowerIntegral
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.JointMinimizing
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.IntervalDilation


/-! Integrated latter-half minimizing-segment estimates in actual polar coordinates.
Source: Cheeger--Colding 1996, Theorem 2.11, (2.19)--(2.21), printed pp. 199--200. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff _root_.Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Geometry.Curvature Geometry.Riemannian.Exponential
open Geometry.Riemannian.Geodesic Geometry.Riemannian.CovariantDerivativeAlong
open Geometry.Riemannian.Variation Geometry.Riemannian.NormalCoordinates Integral.Measure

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

/-- The actual canonical unit-parameter segment to a normal polar endpoint
is the same radial geodesic with the length factor in its parameter. -/
theorem minJoin_normalPolarMap
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : Metric.sphere (0 : E) 1) {s : ℝ}
    (hs : s ∈ normalPolarRayDomain g hEnorm p u) (t : ℝ) :
    minJoin g hEnorm p (normalPolarMap g hEnorm p (u, s)) t =
      normalPolarMap g hEnorm p (u, s * t) := by
  rw [normalPolarMap, minJoin_exp_eq_of_mem_segmentInt g hEnorm p hs.2]
  change intrinsicGeodesic g hEnorm p (normalFrame g p (s • (u : E))) t =
    intrinsicGeodesic g hEnorm p (normalFrame g p ((s * t) • (u : E))) 1
  rw [← intrinsicGeodesic_smul]
  congr 1
  rw [map_smul, map_smul, smul_smul, mul_comm]

/-- The length-weighted canonical half-segment integral agrees exactly with
its arc-length polar parameterization. -/
theorem halfSegmentIntegral_normalPolar
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : Metric.sphere (0 : E) 1) {s : ℝ}
    (hs : s ∈ normalPolarRayDomain g hEnorm p u)
    (e : M → ℝ≥0∞) (he : Measurable e) :
    riemannianEDist I p (normalPolarMap g hEnorm p (u, s)) *
      (∫⁻ t in Icc (1 / 2 : ℝ) 1,
        e (minJoin g hEnorm p (normalPolarMap g hEnorm p (u, s)) t)) =
      ∫⁻ t in Icc (s / 2) s, e (normalPolarMap g hEnorm p (u, t)) := by
  have hm : Measurable (fun t : ℝ => e (normalPolarMap g hEnorm p (u, t))) :=
    he.comp ((normalPolarMap_measurable g hEnorm p).comp
      (measurable_const.prodMk measurable_id))
  have hp := Real.setLIntegral_comp_mul_Icc _ hm hs.1 (1 / 2) 1
  simp only [mul_one, mul_one_div] at hp
  rw [normalPolarMap, riemannianEDist_normalPolar_eq_of_mem_rayDomain g hEnorm p u hs]
  rw [← hp]
  congr 1
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only
  exact congrArg e (minJoin_normalPolarMap g hEnorm p u hs t)

/-- The fixed-center endpoint half-segment estimate for the actual canonical
minimizing segments, with the required arc-length factor. -/
theorem lintegral_minJoin_half_le_ball_integral
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) (p : M) {q R : ℝ} (hq : 0 ≤ q)
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I p y < ENNReal.ofReal R}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (e : M → ℝ≥0∞) (he : Measurable e) :
    (∫⁻ y in {y : M | riemannianEDist I p y < ENNReal.ofReal R},
      riemannianEDist I p y *
        (∫⁻ t in Icc (1 / 2 : ℝ) 1, e (minJoin g hEnorm p y t))
      ∂riemannianVolumeMeasure I M g) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) * ENNReal.ofReal R *
        ∫⁻ y in {y : M | riemannianEDist I p y < ENNReal.ofReal R},
          e y ∂riemannianVolumeMeasure I M g := by
  have hp := lintegral_ball_le_normalPolar g hEnorm p R
    (fun y => riemannianEDist I p y *
      (∫⁻ t in Icc (1 / 2 : ℝ) 1, e (minJoin g hEnorm p y t)))
  apply hp.trans
  convert lintegral_half_segments_le_ball_integral g hEnorm hn p hq hRic e he using 1
  apply lintegral_congr
  intro u
  apply setLIntegral_congr_fun
    ((measurableSet_normalPolarRayDomain g hEnorm p u).inter measurableSet_Iio)
  intro s hs
  dsimp only
  rw [halfSegmentIntegral_normalPolar g hEnorm p u hs.1 e he, mul_comm]

end
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
