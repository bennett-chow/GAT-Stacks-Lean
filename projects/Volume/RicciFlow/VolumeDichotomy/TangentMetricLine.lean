/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentSliceTopology
import DifferentialGeometry.Geometry.Geodesic.Minimizing.MetricSegmentRegularity
import DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.Basic

/-! An actual metric line in a native slice becomes a genuine minimizing
Riemannian geodesic through its smooth slice realization. Smoothness and the
geodesic equation follow from metric-segment regularity; neither is assumed. -/
noncomputable section
open Bundle Manifold Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian
open scoped Bundle Manifold ContDiff Topology ENNReal
universe u uE uH
namespace RicciFlow.VolumeDichotomy
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

namespace RiemannianSliceRealization
variable {X : Type u} [MetricSpace X] (R : RiemannianSliceRealization (I := I) X)

omit [CompleteSpace E] in
/-- Pulling an actual distance-preserving native line into its smooth
realization gives the genuine geodesic equation, without a smoothness premise. -/
theorem metricLine_geodesic
    (γ : ℝ → X) (hγ : ∀ s t, edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    Geodesic.IsGeodesic R.model.metric (fun t => R.identify.symm (γ t)) := by
  let : Bundle.RiemannianBundle (fun x : R.model.M => TangentSpace I x) :=
    ⟨R.model.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : R.model.M => TangentSpace I x) :=
    ⟨⟨R.model.metric.inner, R.model.metric.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : MetrizableSpace R.model.M := Manifold.metrizableSpace I R.model.M
  let : T3Space R.model.M := inferInstance
  let : EMetricSpace R.model.M := EMetricSpace.ofRiemannianMetric I R.model.M
  let : MetricSpace R.model.M := EMetricSpace.toMetricSpace
    (fun x y => by
      change riemannianEDistOf R.model.metric x y ≠ (∞ : ℝ≥0∞)
      rw [← R.edist_eq]
      exact edist_ne_top _ _)
  have hmetric (x y : R.model.M) : edist x y = riemannianEDistOf R.model.metric x y := rfl
  have hdist (s t : ℝ) :
      dist (R.identify.symm (γ s)) (R.identify.symm (γ t)) = |s - t| := by
    have h := hγ s t
    rw [← R.identify.apply_symm_apply (γ s), ← R.identify.apply_symm_apply (γ t),
      R.edist_eq] at h
    rw [dist_edist, hmetric, h, ENNReal.toReal_ofReal (abs_nonneg _)]
  intro t
  have hreg := contMDiffAt_and_geodesicEquationAt_of_metric_segment
    R.model.metric hmetric (fun s => R.identify.symm (γ s)) t (R := 1) zero_lt_one
    (by intro s _ v _; rw [hdist]; congr 1; ring)
  exact hreg.2.1

omit [CompleteSpace E] in
/-- The distance part of a minimizing line, in the intrinsic metric bundle
chosen by the caller. The norm compatibility is the standard metric-norm law. -/
theorem metricLine_isMinimizingLine
    [Bundle.RiemannianBundle (fun x : R.model.M => TangentSpace I x)]
    (hmetric : IsMetricNorm (I := I) R.model.metric)
    (γ : ℝ → X) (hγ : ∀ s t, edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    IsMinimizingLine R.model.metric (fun t => R.identify.symm (γ t)) := by
  let : IsContinuousRiemannianBundle E (fun x : R.model.M => TangentSpace I x) :=
    hmetric.isContinuousRiemannianBundle
  refine ⟨R.metricLine_geodesic γ hγ, ?_⟩
  intro s t hst
  rw [← riemannianEDistOf_eq_riemannianEDist R.model.metric hmetric,
    ← R.edist_eq, R.identify.apply_symm_apply, R.identify.apply_symm_apply, hγ,
    abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]

end RiemannianSliceRealization
end RicciFlow.VolumeDichotomy
