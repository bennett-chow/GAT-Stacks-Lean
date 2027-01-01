/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.EuclideanStaticReduction
import RicciFlow.Bamler.Regularity.ForwardReduction
import RicciFlow.Pseudolocality.CurvatureVolume.InitialConvergence
import RicciFlow.Pseudolocality.CurvatureVolume.ForwardScale
import RicciFlow.Pseudolocality.CurvatureVolume.FixedBall
import RicciFlow.Pseudolocality.CurvatureVolume.Restriction
import RicciFlow.Pseudolocality.CurvatureVolume.LowDimension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs

/-!
# The actual forward convergence consumer, reduced to sharp Euclidean C1 isoperimetry

This is a modular reduction; Regularity.Forward supplies the proved producer. The
sharp Euclidean C1 isoperimetric theorem is an explicit premise here. Every other geometric
input comes from genuine time-zero Euclidean convergence and actual solutions.
The time domains may vary with the sequence and may have open terminal faces.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Pseudolocality RicciFlow.Geometry.Metric
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
universe u uE uH
namespace RicciFlow.Bamler.Regularity
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- The receiving convergence theorem with every parabolic step discharged.
The Euclidean premise is discharged in Regularity.Forward. -/
theorem forward_flat_control_of_euclidean_isoperimetry
    (hEuclidean : 2 ≤ Module.finrank ℝ E →
      RicciFlow.Geometry.Comparison.Isoperimetry.EuclideanC1Isoperimetric (Module.finrank ℝ E))
    (D : ℕ → RealTimeInterval) (F : ∀ i, PointedFlowData.{u, uE, uH} I (D i))
    [∀ i, CompactSpace (F i).M]
    (hzero : ∀ i, 0 ∈ (D i).carrier)
    (hinterval : ∀ i, OrdConnected (D i).carrier)
    (hregular : ∀ i, interior (D i).carrier ⊆ (D i).regular)
    (hloc : ∀ i b, 0 < b → b ∈ (D i).carrier →
      LocallySmoothOn (F i).S.base.metric (Icc 0 b))
    (P : PointedRiemannianManifold.{u, uE, uH} I)
    (Phi : PointedRiemannianConvergenceMaps
      ({ obj := fun i => (F i).atTime 0 } : PointedRiemannianSeq I) P id)
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (hEucl : EuclideanMetricModel P.metric (Module.finrank ℝ E))
    {R T η : ℝ} (hR : 0 < R) (hT : 0 < T) (hη : 0 < η) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc (0 : ℝ) T ∩ (D i).carrier,
      ∀ x ∈ riemannianBallOf ((F i).S.base.metric 0) (F i).basepoint R,
        curvatureNorm ((F i).S.base.metric t) x ≤ η := by
  exact forward_flat_control_of_curvatureVolume_provider
    (fun hn => closed_curvature_volume_of_euclidean_isoperimetry hn (hEuclidean hn))
    D F hzero hinterval hregular hloc P Phi C hcanonical hEucl hR hT hη

end RicciFlow.Bamler.Regularity
