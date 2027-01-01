/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.Theorems
import RicciFlow.Bamler.Regularity.ForwardReduction
import RicciFlow.Pseudolocality.CurvatureVolume.InitialConvergence
import RicciFlow.Pseudolocality.CurvatureVolume.ForwardScale
import RicciFlow.Pseudolocality.CurvatureVolume.FixedBall
import RicciFlow.Pseudolocality.CurvatureVolume.Restriction
import RicciFlow.Pseudolocality.CurvatureVolume.LowDimension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs

/-! # Forward control on fixed initial balls from actual Euclidean convergence

One eventual index controls every point and every existing time in a fixed
window. The initial hypotheses are derived from the actual convergence maps,
canonical exhausting domains, and ambient ball coverage. No future convergence
or Bamler regularity theorem enters the proof.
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

/-- One index gives uniform full-curvature control on the entire initial ball and all actual
times, including zero and included terminal times. All dimensions are covered; components are
handled without connectedness assumptions. -/
theorem forward_flat_control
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
        curvatureNorm ((F i).S.base.metric t) x ≤ η :=
  forward_flat_control_of_curvatureVolume_provider
    (fun hn => closed_curvature_volume_pseudolocality hn)
    D F hzero hinterval hregular hloc P Phi C hcanonical hEucl hR hT hη

/-- Forward control for varying half-open intervals, using only contained compact slabs and no
continuation to a missing terminal face. -/
theorem forward_flat_control_closedOpen
    (b : ℕ → ℝ) (hb : ∀ i, 0 < b i)
    (F : ∀ i, PointedFlowData.{u, uE, uH} I (RealTimeInterval.closedOpen 0 (b i) (hb i)))
    [∀ i, CompactSpace (F i).M]
    (hloc : ∀ i s, 0 < s → s < b i →
      LocallySmoothOn (F i).S.base.metric (Icc 0 s))
    (P : PointedRiemannianManifold.{u, uE, uH} I)
    (Phi : PointedRiemannianConvergenceMaps
      ({ obj := fun i => (F i).atTime 0 } : PointedRiemannianSeq I) P id)
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (hEucl : EuclideanMetricModel P.metric (Module.finrank ℝ E))
    {R T η : ℝ} (hR : 0 < R) (hT : 0 < T) (hη : 0 < η) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc (0 : ℝ) T ∩ Ico 0 (b i),
      ∀ x ∈ riemannianBallOf ((F i).S.base.metric 0) (F i).basepoint R,
        curvatureNorm ((F i).S.base.metric t) x ≤ η :=
  forward_flat_control_closedOpen_of_provider
    (fun hn => closed_curvature_volume_pseudolocality hn)
    b hb F hloc P Phi C hcanonical hEucl hR hT hη

/-- Forward control for varying closed intervals, including zero-duration intervals and the
included terminal faces. -/
theorem forward_flat_control_closed
    (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (F : ∀ i, PointedFlowData.{u, uE, uH} I (RealTimeInterval.closed 0 (b i) (hb i)))
    [∀ i, CompactSpace (F i).M]
    (hloc : ∀ i s, 0 < s → s ≤ b i →
      LocallySmoothOn (F i).S.base.metric (Icc 0 s))
    (P : PointedRiemannianManifold.{u, uE, uH} I)
    (Phi : PointedRiemannianConvergenceMaps
      ({ obj := fun i => (F i).atTime 0 } : PointedRiemannianSeq I) P id)
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (hEucl : EuclideanMetricModel P.metric (Module.finrank ℝ E))
    {R T η : ℝ} (hR : 0 < R) (hT : 0 < T) (hη : 0 < η) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc (0 : ℝ) T ∩ Icc 0 (b i),
      ∀ x ∈ riemannianBallOf ((F i).S.base.metric 0) (F i).basepoint R,
        curvatureNorm ((F i).S.base.metric t) x ≤ η :=
  forward_flat_control_closed_of_provider
    (fun hn => closed_curvature_volume_pseudolocality hn)
    b hb F hloc P Phi C hcanonical hEucl hR hT hη

end RicciFlow.Bamler.Regularity
