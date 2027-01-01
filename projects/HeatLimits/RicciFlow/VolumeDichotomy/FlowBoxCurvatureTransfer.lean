/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SplitRegularSliceFactors
import RicciFlow.VolumeDichotomy.CanonicalSliceCurvatureBounds
import RicciFlow.VolumeDichotomy.LocalAmbientRank
import RicciFlow.VolumeDichotomy.NormedProductCurvatureRank
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.CurvatureOperator

/-! # Intrinsic curvature on full native flow boxes and their specified three-factors -/
noncomputable section
open Set Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
universe u
variable {h : ℝ} {F : MetricFlow.{u} (Iio h)}
  (hin : (Iio h).Nontrivial)
  (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
  {a r : ℝ}

/-- Scalar, every curvature-derivative norm and the full curvature cone on
the genuine transported metric are those of the target slice at the actual point. -/
theorem full_flowBox_curvature_at
    (hru : ∀ z : SliceManifold F a 4,
      r ∈ (F.regularPartSpacetime ordConnected_Iio hin hc).survivalTimes (z : F.regularPart))
    (z : (⊤ : TopologicalSpace.Opens (SliceManifold F a 4))) :
    let A : TopologicalSpace.Opens (SliceManifold F a 4) := ⊤
    let φ := SliceManifold.flowBoxMap ordConnected_Iio hin hc A r (fun y _ => hru y)
    let g := SliceManifold.flowBoxMetric ordConnected_Iio hin hc A r
    let G := SliceManifold.metric F r 4
    metricScalarAt g z = metricScalarAt G (φ z) ∧
      (∀ j, curvDerivNorm j g z = curvDerivNorm j G (φ z)) ∧
      (metricAlgebraicCurvatureTensorAt g z ∈ algebraicCurvatureOperatorNonnegativeCone ↔
        metricAlgebraicCurvatureTensorAt G (φ z) ∈ algebraicCurvatureOperatorNonnegativeCone) := by
  intro A φ g G
  let hr := fun y (_ : y ∈ A) => hru y
  have he := SliceManifold.isLocalDiffeomorph_flowBoxMap ordConnected_Iio hin hc A r hr
  have hg : g = localPullMetric G φ he :=
    SliceManifold.flowBoxMetric_eq ordConnected_Iio hin hc A r hr
  rw [hg]
  exact ⟨metricScalarAt_localPull G φ he z,fun j => curvDerivNorm_localPullMetric G φ he j z,
    metricAlgebraicCurvatureTensorAt_localPullMetric_mem_nonnegativeCone_iff G φ he z⟩

set_option maxHeartbeats 500000 in
-- The intrinsic product rank comparison reduces two different native chart models.
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A positive rank-one ambient slice gives the actual rank and curvature cone
on the three-metric of any genuine product in a surviving full flow box.
The product map may reach only a proper open subset of the later native slice. -/
theorem full_flowBox_product_factor_rank_one
    (hcone : AmbientRegularCurvatureCone F)
    (hru : ∀ z : SliceManifold F a 4,
      r ∈ (F.regularPartSpacetime ordConnected_Iio hin hc).survivalTimes (z : F.regularPart))
    (hrank : ∀ x : SliceManifold F r 4,
      ambientRankUpToTwo (SliceManifold.metric F r 4) x = 1 ∧
        0 < metricScalarAt (SliceManifold.metric F r 4) x)
    {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N] [T2Space N]
    (hd : Module.finrank ℝ E = 3)
    (q : SmoothRiemannianMetric 𝓘(ℝ,E) N)
    (Φ : (N × ℝ) ≃ₘ⟮𝓘(ℝ,E).prod 𝓘(ℝ,ℝ), 𝓡 4⟯ (⊤ : TopologicalSpace.Opens (SliceManifold F a 4)))
    (hprod : Diffeomorph.pullbackMetricCross (SliceManifold.flowBoxMetric ordConnected_Iio hin hc
      (⊤ : TopologicalSpace.Opens (SliceManifold F a 4)) r) Φ = q.prod (euclideanMetric (E := ℝ)))
    (y : N) :
    nativeMetricCurvatureRank q y = 1 ∧
      metricAlgebraicCurvatureTensorAt q y ∈ algebraicCurvatureOperatorNonnegativeCone := by
  let A : TopologicalSpace.Opens (SliceManifold F a 4) := ⊤
  let g := SliceManifold.flowBoxMetric ordConnected_Iio hin hc A r
  let p : N × ℝ := (y,0)
  let φ := SliceManifold.flowBoxMap ordConnected_Iio hin hc A r (fun z _ => hru z)
  let x := φ (Φ p)
  obtain ⟨hS,hjets,hcone'⟩ := full_flowBox_curvature_at hin hc hru (Φ p)
  have hc' := hcone'.mpr (sliceMetric_cone_of_regular_charts F ordConnected_Iio hin r 4
    (fun ψ hs => hcone ψ r hs) x)
  have hr := (hrank x).1
  have hp := (hrank x).2
  have hn : curvDerivNorm 0 (SliceManifold.metric F r 4) x =
      metricScalarAt (SliceManifold.metric F r 4) x := by
    by_contra hn
    simp [ambientRankUpToTwo,rankUpToTwo,hp.ne',hn] at hr
  have hloc : localPullMetric g Φ Φ.isLocalDiffeomorph = q.prod (euclideanMetric (E := ℝ)) :=
    (Diffeomorph.pullbackMetricCross_eq_localPullMetric g Φ).symm.trans hprod
  have hpos : 0 < metricScalarAt g (Φ p) := hS ▸ hp
  refine ⟨(normed_factor_rank_one_iff_ambient_norm
    (E := E) (F := ℝ) (L := EuclideanSpace ℝ (Fin 4)) (I := 𝓘(ℝ,E)) (J := 𝓘(ℝ,ℝ)) (B := 𝓡 4)
    (M := N) (N := ℝ) (P := A) q (euclideanMetric (E := ℝ)) g Φ Φ.isLocalDiffeomorph hloc p hd
    (by simp) hc' hpos).mpr ((hjets 0).trans (hn.trans hS.symm)),?_⟩
  exact factor_cone_of_normed_product_chart (E := E) (F := ℝ) (L := EuclideanSpace ℝ (Fin 4))
    (I := 𝓘(ℝ,E)) (J := 𝓘(ℝ,ℝ)) (B := 𝓡 4) (M := N) (N := ℝ) (P := A)
    q (euclideanMetric (E := ℝ)) g Φ Φ.isLocalDiffeomorph hloc p hc'

end RicciFlow.VolumeDichotomy
