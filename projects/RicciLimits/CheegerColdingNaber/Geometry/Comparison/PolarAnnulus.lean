/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.HalfSegmentIntegral

/-! Actual weighted annuli integrate through the minimizing polar domain.
The cut-locus null set is handled by the pinned full polar identity. -/

noncomputable section
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Bundle Manifold Set Filter MeasureTheory
open DifferentialGeometry Geometry.Curvature Geometry.Riemannian.Exponential
open Geometry.Riemannian.Geodesic Integral.Measure
open scoped Manifold ContDiff _root_.Topology ENNReal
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

/-- Nonnegative measurable functions integrate on actual half-open
metric annuli by canonical normal polar coordinates. -/
theorem lintegral_annulus_eq_normalPolar
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : M → ℝ≥0∞) (he : Measurable e) :
    (∫⁻ y in {y : M | ENNReal.ofReal a < riemannianEDist I p y ∧
        riemannianEDist I p y ≤ ENNReal.ofReal b}, e y ∂riemannianVolumeMeasure I M g) =
      ∫⁻ u : Metric.sphere (0 : E) 1,
        ∫⁻ t in normalPolarRayDomain g hEnorm p u ∩ Ioc a b,
          e (normalPolarMap g hEnorm p (u, t)) *
            ENNReal.ofReal (normalPolarJacobian g hEnorm p t u)
          ∂(volume : Measure ℝ)
        ∂(volume : Measure E).toSphere := by
  let A : Set M := {y : M | ENNReal.ofReal a < riemannianEDist I p y ∧
    riemannianEDist I p y ≤ ENNReal.ofReal b}
  have hdist : Continuous (fun y : M => riemannianEDist I p y) :=
    (continuous_riemannianEDist_to (I := I) p).congr (fun _ => Manifold.riemannianEDist_comm)
  have hA : MeasurableSet A := (hdist.measurable measurableSet_Ioc)
  have hpolar := lintegral_polarJacobian_minimizingInterior g hEnorm p
    (A.indicator e) (he.indicator hA)
  rw [lintegral_indicator hA] at hpolar
  rw [hpolar]
  apply lintegral_congr
  intro u
  rw [inter_comm, ← setLIntegral_indicator measurableSet_Ioc]
  apply setLIntegral_congr_fun (measurableSet_normalPolarRayDomain g hEnorm p u)
  intro t ht
  have hmem : normalPolarMap g hEnorm p (u, t) ∈ A ↔ t ∈ Ioc a b := by
    change (ENNReal.ofReal a < riemannianEDist I p (normalPolarMap g hEnorm p (u, t)) ∧
      riemannianEDist I p (normalPolarMap g hEnorm p (u, t)) ≤ ENNReal.ofReal b) ↔ _
    rw [normalPolarMap, riemannianEDist_normalPolar_eq_of_mem_rayDomain g hEnorm p u ht,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha, ENNReal.ofReal_le_ofReal_iff hb]
    rfl
  by_cases htA : t ∈ Ioc a b
  · change A.indicator e (normalPolarMap g hEnorm p (u, t)) * _ = _
    rw [Set.indicator_of_mem (hmem.mpr htA), Set.indicator_of_mem htA]
  · change A.indicator e (normalPolarMap g hEnorm p (u, t)) * _ = _
    rw [Set.indicator_of_notMem (fun h => htA (hmem.mp h)),
      Set.indicator_of_notMem htA, zero_mul]
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
