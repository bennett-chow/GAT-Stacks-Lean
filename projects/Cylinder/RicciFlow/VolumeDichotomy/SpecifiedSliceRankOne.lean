/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedRankOnePast
import RicciFlow.VolumeDichotomy.SpecificFactorCurvature
import RicciFlow.VolumeDichotomy.RegularSliceCurvatureOperator

/-! # Positive scalar and actual rank one on the specified complete three-manifold -/
noncomputable section
open Set Bamler Bamler.MetricFlow DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
attribute [local instance] SpecificMetricThreeFactor.metricSpace SpecificMetricThreeFactor.charted
  SpecificMetricThreeFactor.smooth
/-- A capped-rank-one positive ambient slice gives the exact curvature rank of
every point of each specific three-dimensional product realization of that slice. -/
theorem specified_slice_factor_rank_one
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)
    (t : Iio h) (y : L.factor.Slice t) (hreg : ∀ z, F.HasLocalDimension ⟨t, z⟩ 4)
    (hint : F.IsIntrinsicAt t) (hc : AmbientRegularCurvatureCone F)
    (hrank : ∀ x : SliceManifold F t 4,
      ambientRankUpToTwo (SliceManifold.metric F t 4) x = 1 ∧
        0 < metricScalarAt (SliceManifold.metric F t 4) x) :
    let B := splitRegularSliceRealization L t y hreg hint
    ∀ (D : SpecificMetricThreeFactor B.model.metric (L.factor.Slice t)) (p : D.Carrier),
      nativeMetricCurvatureRank D.metric p = 1 ∧ 0 < metricScalarAt D.metric p := by
  intro B D p
  let q : D.Carrier × ℝ := (p,0)
  let x := D.product q
  obtain ⟨hr,hp⟩ := hrank x
  have hcone := sliceMetric_cone_of_regular_charts F ordConnected_Iio
    (show (Iio h).Nontrivial from
      ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩) t 4
    (fun φ ht => hc φ t ht) x
  have hs : curvDerivNorm 0 B.model.metric x = metricScalarAt B.model.metric x := by
    by_contra hn
    change rankUpToTwo (metricScalarAt B.model.metric x)
      (curvDerivNorm 0 B.model.metric x) = 1 at hr
    change 0 < metricScalarAt B.model.metric x at hp
    simp [rankUpToTwo,hp.ne',hn] at hr
  exact ⟨(D.rank_one_iff q hcone hp).mpr hs,(D.scalar_product q) ▸ hp⟩

end RicciFlow.VolumeDichotomy
