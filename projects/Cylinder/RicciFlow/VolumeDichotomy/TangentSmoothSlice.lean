/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SmoothTangentShrinkerGaussian
import RicciFlow.VolumeDichotomy.TangentRetainedRegularity

/-! Genuine Riemannian realizations of complete metric slices. A realization
identifies the actual intrinsic Riemannian distance with the native slice
distance. Completeness is derived, not separately postulated. These objects
are the geometric outputs of Bamler III2.18 and CMZ1.2/Corollary1.3. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Bundle Manifold ContDiff Topology ENNReal
universe u uE uH
namespace RicciFlow.VolumeDichotomy
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- An actual metric slice identified with a genuine smooth pointed metric.
The distance equation uses the true intrinsic length distance. -/
structure RiemannianSliceRealization (X : Type u) [MetricSpace X] where
  model : PointedRiemannianManifold.{u, uE, uH} I
  identify : model.M ≃ X
  edist_eq : ∀ x y, edist (identify x) (identify y) = riemannianEDistOf model.metric x y

namespace RiemannianSliceRealization
variable {X : Type u} [MetricSpace X] (R : RiemannianSliceRealization (I := I) X)

omit [CompleteSpace E] [I.Boundaryless] in
/-- A genuine realization of a complete metric slice is Riemannian complete.
Thus a published smooth-slice identification need not assume completeness
again as an independent output. -/
theorem metricComplete [CompleteSpace X] : MetricComplete R.model := by
  let : Bundle.RiemannianBundle (fun x : R.model.M => TangentSpace I x) :=
    ⟨R.model.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : R.model.M => TangentSpace I x) :=
    ⟨⟨R.model.metric.inner, R.model.metric.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : MetrizableSpace R.model.M := Manifold.metrizableSpace I R.model.M
  let : T3Space R.model.M := inferInstance
  let : EMetricSpace R.model.M := EMetricSpace.ofRiemannianMetric I R.model.M
  change CompleteSpace R.model.M
  let e : R.model.M ≃ᵢ X := { R.identify with isometry_toFun := R.edist_eq }
  exact e.completeSpace

omit [CompleteSpace E] [I.Boundaryless] in
/-- Completeness in the metric API used by Bishop--Gromov and shrinker
rigidity follows from the native complete slice. -/
theorem riemannianMetricComplete [CompleteSpace X] :
    RiemannianMetricComplete R.model.metric :=
  ⟨MetricComplete.complete R.model R.metricComplete⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] in
/-- Distances in a smooth realization are the actual native slice distances;
this directly transfers kernel reference-point estimates to Bishop--Gromov. -/
theorem reference_edist_le (x y : R.model.M) {D : ℝ}
    (h : edist (R.identify x) (R.identify y) ≤ ENNReal.ofReal D) :
    riemannianEDistOf R.model.metric x y ≤ ENNReal.ofReal D := by
  rwa [R.edist_eq] at h

end RiemannianSliceRealization

/-- The genuine smooth shrinking geometry of one negative soliton slice.
Neither curvature sign nor Gaussian/nonGaussian behavior is part of the
realization; those are separate geometric conclusions. -/
structure ShrinkerSliceRealization (X : Type u) [MetricSpace X]
    extends RiemannianSliceRealization (I := I) X where
  [connected : ConnectedSpace model.M]
  potential : C^∞⟮I, model.M; ℝ⟯
  sigma : ℝ
  sigma_pos : 0 < sigma
  soliton : gradientRicciSoliton model.metric potential sigma

end RicciFlow.VolumeDichotomy
