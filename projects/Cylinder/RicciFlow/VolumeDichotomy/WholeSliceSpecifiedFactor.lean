/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WholeSliceHeatCoordinate
import RicciFlow.VolumeDichotomy.CanonicalCoordinateProductFamily
import RicciFlow.VolumeDichotomy.SpecifiedBusemannFactor
import RicciFlow.VolumeDichotomy.FixedProductAncientFactor

/-! # One fixed specified smooth ancient factor from an actual ordinary whole slice -/
noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u v
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- A genuine ordinary whole-slice flow, its actual canonical Fourier heat
coordinate, and its actual reference metric split produce one fixed smooth
three-factor carrying an ordinary ancient Ricci flow. The reference factor is
the specified Y, and the same product respects the canonical coordinate at all
times. No all-time product or factor Ricci-flow existence is assumed. -/
theorem wholeSlice_exists_fixed_specified_ancient_factor
    {X : Type u} [MetricSpace X] [CompleteSpace X]
    (R : RiemannianSliceRealization (I := I) X) [ConnectedSpace R.model.M]
    (hdim : Module.finrank ℝ E = 4)
    {Y : Type v} [MetricSpace Y] (L : WithLp 2 (Y × ℝ) ≃ᵢ X) (y₀ : Y)
    (g : ℝ → SmoothRiemannianMetric I R.model.M) (hg₀ : g 0 = R.model.metric)
    {τ : ℝ} (hτ : 0 < τ) (hg : RicciFlow.Geometry.IsRicciFlowOn g (Iio τ))
    (hRic : ∀ r < τ, ∀ x : R.model.M, ∀ w : TangentSpace I x,
      0 ≤ ricciTensor (g r) x w w)
    (b : ℝ → R.model.M → ℝ)
    (hcanonical : ∀ x, b 0 x = (L.symm (R.identify x)).ofLp.2)
    (hsmooth : ∀ r < τ, ContMDiff I 𝓘(ℝ, ℝ) ∞ (b r))
    (hlap : ∀ r < τ, ∀ x, laplacian (LeviCivita (g r)) (g r) (b r) x = 0)
    (hunit : ∀ r < τ, ∀ x,
      (g r).inner x (gradientFun (g r) (b r) x) (gradientFun (g r) (b r) x) = 1)
    (hheat : ∀ k a c, c < τ → ∀ d, d < τ → ∀ hcd : c ≤ d,
      IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g)
        (fun r x => Real.exp (-k ^ 2 * r) * Real.cos (k * (b r x-a)))) :
    ∃ D : SpecificMetricThreeFactor R.model.metric Y,
      let _ : MetricSpace D.Carrier := D.metricSpace
      let _ := D.charted
      let _ := D.smooth
      let _ := D.sigmaCompact
      let q := fun r => (Diffeomorph.pullbackMetricCross (g r) D.product).sliceFst 0
      (∀ r < τ, Diffeomorph.pullbackMetricCross (g r) D.product =
        (q r).prod (euclideanMetric (E := ℝ))) ∧
      (∀ r < τ, ∀ (n : D.Carrier) (z : ℝ), b r (D.product (n, z)) = z) ∧
      IsSolutionOn (fixedProductAncientSolution q) := by
  have hRic₀ : RicciBoundedBelow R.model.metric 0 := by
    intro x w
    rw [zero_mul]
    rw [← hg₀]
    exact hRic 0 hτ x w
  obtain ⟨D, _, hDcoord⟩ := R.exists_specific_complete_smooth_threeFactor hdim hRic₀ L y₀
  let _ : MetricSpace D.Carrier := D.metricSpace
  let _ := D.charted
  let _ := D.smooth
  let _ := D.sigmaCompact
  obtain ⟨B, V, hstat, _, hpar, hdual, hgrad⟩ :=
    wholeSlice_exists_common_parallel_coordinate_normal hτ hg hRic b hsmooth hlap hunit hheat
  have hcoord (n : D.Carrier) (z : ℝ) : B (D.product (n, z)) = z := by
    rw [← hstat 0 hτ, hcanonical]
    exact hDcoord n z
  have hflat : flatModelMetric ℝ = euclideanMetric (E := ℝ) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x w z
    rfl
  have hbase : Diffeomorph.pullbackMetricCross (g 0) D.product =
      D.metric.prod (euclideanMetric (E := ℝ)) := by
    rw [hg₀]
    exact D.pullback.trans (congrArg (D.metric.prod ·) hflat)
  have hp := pullbackMetric_family_eq_product_of_canonical_coordinate
    (fun r : Iio τ => g r) ⟨0, hτ⟩ D.metric D.product B V hbase hcoord
    (hgrad 0 hτ)
    (fun r x w => by rw [hpar r r.2 x]; rfl)
    (fun r x w => hdual r r.2 x w)
  let q := fun r => (Diffeomorph.pullbackMetricCross (g r) D.product).sliceFst 0
  have hprod (r : ℝ) (hr : r < τ) :
      Diffeomorph.pullbackMetricCross (g r) D.product =
        (q r).prod (euclideanMetric (E := ℝ)) := hp ⟨r, hr⟩
  refine ⟨D, hprod, ?_, fixedProductAncientSolution_isSolutionOn hτ hg q D.product hprod⟩
  intro r hr n z
  exact (hstat r hr (D.product (n, z))).trans (hcoord n z)
end RicciFlow.VolumeDichotomy
