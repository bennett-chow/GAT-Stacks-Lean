/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentMetricLine
import RicciFlow.VolumeDichotomy.BusemannSliceFactor

/-! # Native slice metric lines give honest smooth complete factors -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
namespace RiemannianSliceRealization
omit [CompleteSpace E] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A distance-preserving native line produces an actual smooth complete
three-factor. No differentiability of the native line is a premise. -/
theorem hasCompleteSmoothThreeFactor_of_metricLine
    {X : Type u} [MetricSpace X] [CompleteSpace X] (R : RiemannianSliceRealization (I := I) X)
    [ConnectedSpace R.model.M] (hdim : Module.finrank ℝ E = 4)
    (hRic : RicciBoundedBelow R.model.metric 0)
    (γ : ℝ → X) (hγ : ∀ s t, edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    HasCompleteSmoothThreeFactor R.model.metric := by
  let : RiemannianBundle (fun x : R.model.M => TangentSpace I x) :=
    ⟨R.model.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : R.model.M => TangentSpace I x) :=
    ⟨⟨R.model.metric.inner,R.model.metric.contMDiff.continuous,fun _ _ _ => rfl⟩⟩
  exact hasCompleteSmoothThreeFactor_of_minimizing_line R.model.metric hdim
    R.riemannianMetricComplete hRic
    (R.metricLine_isMinimizingLine (isMetricNorm_of_riemannianBundle R.model.metric) γ hγ)
end RiemannianSliceRealization
end RicciFlow.VolumeDichotomy
