/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CanonicalForwardFactor
import RicciFlow.VolumeDichotomy.NativeProductFactorFlow

/-! # Native endpoint Ricci evolution of the actual canonical forward factor -/
noncomputable section
open Bundle Set Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem InteriorGaussianSplit.exists_canonical_full_forward_factor_native
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)
    (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hall : ∀ t : Iio h, ∀ x : F.Slice t, F.HasLocalDimension ⟨t, x⟩ 4)
    (hint : F.IsIntrinsic) (hne : ∀ t : Iio h, Nonempty (F.Slice t))
    (hcone : AmbientRegularCurvatureCone F) (a d : ℝ) (had : a < d) (hd : d < h)
    (y₀ : L.factor.Slice ⟨a, lt_trans had hd⟩) :
    let g := SliceManifold.flowBoxMetric ordConnected_Iio hin hc
      (⊤ : TopologicalSpace.Opens (SliceManifold F a 4))
    ∃ D : SpecificMetricThreeFactor (g a) (L.factor.Slice ⟨a, lt_trans had hd⟩),
      let _ : MetricSpace D.Carrier := D.metricSpace
      let _ := D.charted
      let _ := D.smooth
      let _ := D.sigmaCompact
      let q := fun r => (Diffeomorph.pullbackMetricCross (g r) D.product).sliceFst 0
      (∀ r ∈ Icc a d, Diffeomorph.pullbackMetricCross (g r) D.product =
        (q r).prod (euclideanMetric (E := ℝ))) ∧
      IsSolutionOn (nativeWorldlineClosedSolution q a d had.le) ∧
      RicciFlow.Geometry.IsRicciFlowOn q (Icc a d) := by
  intro g
  obtain ⟨D, hprod, hsol⟩ :=
    L.exists_canonical_full_forward_factor hin hc hall hint hne hcone a d had hd y₀
  let _ : MetricSpace D.Carrier := D.metricSpace
  let _ := D.charted
  let _ := D.smooth
  let _ := D.sigmaCompact
  let q := fun r => (Diffeomorph.pullbackMetricCross (g r) D.product).sliceFst 0
  have hsurv := canonicalFullForwardBox_survival hin hc hall hint hne hcone had.le hd
  refine ⟨D, hprod, hsol, ?_⟩
  exact native_isRicciFlowOn_factor_of_global_product had g
    (canonicalFullForwardBox_isRicciFlowOn hin hc hsurv) q D.product hprod
end RicciFlow.VolumeDichotomy
