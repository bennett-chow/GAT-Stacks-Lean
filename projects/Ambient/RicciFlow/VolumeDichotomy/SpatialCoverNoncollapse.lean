/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SpatialScalarNoncollapse
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalCoverNoncollapse
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalProductScalar

/-! # Actual scalar spatial noncollapse lifts to the genuine universal cover -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [SecondCountableTopology M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace (UniversalCover M) := borel (UniversalCover M)
private local instance : BorelSpace (UniversalCover M) := ⟨rfl⟩
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 1 (UniversalCover M) :=
  IsManifold.of_le (n := ∞) (by decide)

/-- Actual scalar curvature, balls and Riemannian volume under the genuine cover
projection transfer the scalar-controlled noncollapse condition. -/
theorem SpatialScalarNoncollapse.universalCover
    (g : SmoothRiemannianMetric I M) {κ : ℝ} (hnc : SpatialScalarNoncollapse g κ) :
    SpatialScalarNoncollapse (UniversalCover.liftedMetric (I := I) g) κ := by
  intro p r hr hscalar
  have himage := universalCover_image_ball_liftedMetric g p r hr
  have hbase : ∀ y ∈ riemannianBallOf g (UniversalCover.proj p) r,
      metricScalarAt g y ≤ (r⁻¹) ^ 2 := by
    intro y hy
    rw [← himage] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    simpa only [metricScalarAt_lifted_native] using hscalar z hz
  have hopen : IsOpen (riemannianBallOf (UniversalCover.liftedMetric (I := I) g) p r) :=
    isOpen_lt (continuous_riemannianEDist (UniversalCover.liftedMetric (I := I) g) p)
      continuous_const
  have hvol := universalCover_volume_image_le g
    (riemannianBallOf (UniversalCover.liftedMetric (I := I) g) p r) hopen
  rw [himage] at hvol
  exact (hnc (UniversalCover.proj p) r hr hbase).trans hvol

end RicciFlow.VolumeDichotomy
