/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.NativeProductFactorFlowPast
import RicciFlow.VolumeDichotomy.CanonicalCoordinateProductFamily
import RicciFlow.VolumeDichotomy.CommonHarmonicUnitNormal
import RicciFlow.VolumeDichotomy.SpecifiedBusemannFactor
import RicciFlow.VolumeDichotomy.SpatialDiffeomorphFactorNoncollapse
import DifferentialGeometry.Geometry.Metric.CompletenessPullback
import DifferentialGeometry.Geometry.Metric.Product.Completeness

/-! # The fixed specified factor on an ordinary past, from one actual static coordinate -/
noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u v
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- A single actual time-independent canonical coordinate on an ordinary
whole past constructs the fixed specified three-factor at any reference time.
The same product carries native Ricci evolution. Ambient completeness and
noncollapse transfer to it whenever those actual slice properties are supplied. -/
theorem exists_fixed_specified_past_factor_of_static_coordinate
    {X : Type u} [MetricSpace X] [CompleteSpace X]
    (R : RiemannianSliceRealization (I := I) X) [ConnectedSpace R.model.M]
    (hdim : Module.finrank ℝ E = 4) {s τ : ℝ} (hs : s < τ)
    {Y : Type v} [MetricSpace Y] (L : WithLp 2 (Y × ℝ) ≃ᵢ X) (y₀ : Y)
    (g : ℝ → SmoothRiemannianMetric I R.model.M) (hgs : g s = R.model.metric)
    (hg : RicciFlow.Geometry.IsRicciFlowOn g (Iio τ))
    (hRic : ∀ r < τ, ∀ x : R.model.M, ∀ w : TangentSpace I x,
      0 ≤ ricciTensor (g r) x w w)
    (B : C^∞⟮I, R.model.M; ℝ⟯)
    (hcanonical : ∀ x, B x = (L.symm (R.identify x)).ofLp.2)
    (hlap : ∀ r < τ, ∀ x, laplacian (LeviCivita (g r)) (g r) B x = 0)
    (hunit : ∀ r < τ, ∀ x,
      (g r).inner x (gradientFun (g r) B x) (gradientFun (g r) B x) = 1) :
    ∃ D : SpecificMetricThreeFactor R.model.metric Y,
      let _ : MetricSpace D.Carrier := D.metricSpace
      let _ := D.charted
      let _ := D.smooth
      let _ := D.sigmaCompact
      let q := fun r => (Diffeomorph.pullbackMetricCross (g r) D.product).sliceFst 0
      (∀ r < τ, Diffeomorph.pullbackMetricCross (g r) D.product =
        (q r).prod (euclideanMetric (E := ℝ))) ∧
      (∀ (n : D.Carrier) (z : ℝ), B (D.product (n, z)) = z) ∧
      RicciFlow.Geometry.IsRicciFlowOn q (Iio τ) ∧
      ((∀ r < τ, RiemannianMetricComplete (g r)) →
        ∀ r < τ, RiemannianMetricComplete (q r)) ∧
      ∀ κ : ℝ, (∀ r < τ, SpatialScalarNoncollapse (g r) κ) →
        ∀ r < τ, SpatialScalarNoncollapse (q r) (κ/2) := by
  have hRicS : RicciBoundedBelow R.model.metric 0 := by
    intro x w
    rw [zero_mul, ← hgs]
    exact hRic s hs x w
  obtain ⟨D, _, hcoord⟩ := R.exists_specific_complete_smooth_threeFactor hdim hRicS L y₀
  let _ : MetricSpace D.Carrier := D.metricSpace
  let _ := D.charted
  let _ := D.smooth
  let _ := D.sigmaCompact
  obtain ⟨V, _, hpar, hdual, hgrad⟩ :=
    exists_common_parallel_unit_normal_of_harmonic_unit_coordinate hg (convex_Iio τ)
      hRic B s hs hlap hunit
  have hBcoord (n : D.Carrier) (z : ℝ) : B (D.product (n, z)) = z := by
    rw [hcanonical]
    exact hcoord n z
  have hflat : flatModelMetric ℝ = euclideanMetric (E := ℝ) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x w z
    rfl
  have hbase : Diffeomorph.pullbackMetricCross (g s) D.product =
      D.metric.prod (euclideanMetric (E := ℝ)) := by
    rw [hgs, D.pullback, hflat]
  have hp := pullbackMetric_family_eq_product_of_canonical_coordinate
    (fun r : Iio τ => g r) ⟨s, hs⟩ D.metric D.product B V hbase hBcoord
    (hgrad s hs) (fun r x w => by rw [hpar r r.2 x]; rfl)
    (fun r x w => hdual r r.2 x w)
  let q := fun r => (Diffeomorph.pullbackMetricCross (g r) D.product).sliceFst 0
  have hprod (r : ℝ) (hr : r < τ) :
      Diffeomorph.pullbackMetricCross (g r) D.product =
        (q r).prod (euclideanMetric (E := ℝ)) := hp ⟨r, hr⟩
  refine ⟨D, hprod, hBcoord,
    native_isRicciFlowOn_factor_of_global_product_on_past g hg q D.product hprod, ?_, ?_⟩
  · intro hcomplete r hr
    have he := riemannianMetricComplete_pullbackMetricCross (hcomplete r hr) D.product
    rw [hprod r hr] at he
    exact RiemannianMetricComplete.fst_of_prod he (0 : ℝ)
  · intro κ hnc r hr
    exact spatialScalarNoncollapse_of_diffeomorph_product_real (g r) (q r) D.product
      (hprod r hr) (by simpa [DifferentialGeometry.Topology.Morse.MorseModel] using hdim)
      (hnc r hr)
end RicciFlow.VolumeDichotomy
