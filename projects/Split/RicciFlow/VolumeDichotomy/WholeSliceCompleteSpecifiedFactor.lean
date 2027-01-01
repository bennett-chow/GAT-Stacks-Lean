/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WholeSliceSpecifiedFactor

/-! # Completeness and noncollapse of the same fixed specified ancient factor -/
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

/-- Completeness and spatial noncollapse of actual ambient slices pass to the
same fixed factor, with the explicit noncollapse constant κ/2. -/
theorem wholeSlice_exists_fixed_specified_complete_ancient_factor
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
        (fun r x => Real.exp (-k ^ 2 * r) * Real.cos (k * (b r x-a))))
    (hcomplete : ∀ r ≤ 0, RiemannianMetricComplete (g r))
    {κ : ℝ} (hnc : ∀ r ≤ 0, SpatialScalarNoncollapse (g r) κ) :
    ∃ D : SpecificMetricThreeFactor R.model.metric Y,
      let _ : MetricSpace D.Carrier := D.metricSpace
      let _ := D.charted
      let _ := D.smooth
      let _ := D.sigmaCompact
      let q := fun r => (Diffeomorph.pullbackMetricCross (g r) D.product).sliceFst 0
      (∀ r < τ, Diffeomorph.pullbackMetricCross (g r) D.product =
        (q r).prod (euclideanMetric (E := ℝ))) ∧
      (∀ r < τ, ∀ (n : D.Carrier) (z : ℝ), b r (D.product (n, z)) = z) ∧
      IsSolutionOn (fixedProductAncientSolution q) ∧
      (∀ r ≤ 0, RiemannianMetricComplete (q r)) ∧
      ∀ r ≤ 0, SpatialScalarNoncollapse (q r) (κ/2) := by
  obtain ⟨D, hprod, hcoord, _⟩ := wholeSlice_exists_fixed_specified_ancient_factor
    R hdim L y₀ g hg₀ hτ hg hRic b hcanonical hsmooth hlap hunit hheat
  let _ : MetricSpace D.Carrier := D.metricSpace
  let _ := D.charted
  let _ := D.smooth
  let _ := D.sigmaCompact
  let q := fun r => (Diffeomorph.pullbackMetricCross (g r) D.product).sliceFst 0
  refine ⟨D, hprod, hcoord, ?_⟩
  exact fixed_product_complete_ancient_noncollapsed_factor hτ hg q D.product hprod
    (by simpa [DifferentialGeometry.Topology.Morse.MorseModel] using hdim)
    hcomplete hnc
end RicciFlow.VolumeDichotomy
