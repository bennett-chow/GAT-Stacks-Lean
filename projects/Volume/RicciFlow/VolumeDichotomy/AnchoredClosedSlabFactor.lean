/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CommonHarmonicUnitNormal
import RicciFlow.VolumeDichotomy.CanonicalCoordinateProductFamily
import RicciFlow.VolumeDichotomy.SpecifiedBusemannFactor
import RicciFlow.VolumeDichotomy.WorldlineNativeSolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ProductFactor

/-! # A canonically anchored forward flow transports its complete reference factor -/
noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u v
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Actual canonical-coordinate anchoring on a whole-carrier forward flow box
transports the complete initial
specified factor through a closed right window. The resulting factor is a
true closed-slab Ricci solution, smooth through the initial endpoint. No later
slice surjectivity or completeness is assumed. -/
theorem anchoredClosedSlab_exists_fixed_specified_factor
    {X : Type u} [MetricSpace X] [CompleteSpace X]
    (R : RiemannianSliceRealization (I := I) X) [ConnectedSpace R.model.M]
    (hdim : Module.finrank ℝ E = 4) (a d : ℝ) (had : a < d)
    {Y : Type v} [MetricSpace Y] (L : WithLp 2 (Y × ℝ) ≃ᵢ X) (y₀ : Y)
    (g : ℝ → SmoothRiemannianMetric I R.model.M) (hgₐ : g a = R.model.metric)
    (hg : RicciFlow.Geometry.IsRicciFlowOn g (Icc a d))
    (hRic : ∀ r ∈ Icc a d, ∀ x : R.model.M, ∀ w : TangentSpace I x,
      0 ≤ ricciTensor (g r) x w w)
    (b : ℝ → R.model.M → ℝ)
    (hcanonical : ∀ x, b a x = (L.symm (R.identify x)).ofLp.2)
    (hsmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (b a))
    (hlap : ∀ r ∈ Icc a d, ∀ x, laplacian (LeviCivita (g r)) (g r) (b r) x = 0)
    (hunit : ∀ r ∈ Icc a d, ∀ x,
      (g r).inner x (gradientFun (g r) (b r) x) (gradientFun (g r) (b r) x) = 1)
    (hanchor : ∀ r ∈ Icc a d, ∀ x, b r x = b a x) :
    ∃ D : SpecificMetricThreeFactor R.model.metric Y,
      let _ : MetricSpace D.Carrier := D.metricSpace
      let _ := D.charted
      let _ := D.smooth
      let _ := D.sigmaCompact
      let q := fun r => (Diffeomorph.pullbackMetricCross (g r) D.product).sliceFst 0
      (∀ r ∈ Icc a d, Diffeomorph.pullbackMetricCross (g r) D.product =
        (q r).prod (euclideanMetric (E := ℝ))) ∧
      (∀ r ∈ Icc a d, ∀ (n : D.Carrier) (z : ℝ), b r (D.product (n, z)) = z) ∧
      IsSolutionOn (nativeWorldlineClosedSolution q a d had.le) := by
  have ha : a ∈ Icc a d := left_mem_Icc.mpr had.le
  have hRicₐ : RicciBoundedBelow R.model.metric 0 := by
    intro x w
    rw [zero_mul, ← hgₐ]
    exact hRic a ha x w
  obtain ⟨D, _, hDcoord⟩ := R.exists_specific_complete_smooth_threeFactor hdim hRicₐ L y₀
  let _ : MetricSpace D.Carrier := D.metricSpace
  let _ := D.charted
  let _ := D.smooth
  let _ := D.sigmaCompact
  let B : C^∞⟮I, R.model.M; ℝ⟯ := ⟨b a, hsmooth⟩
  have hstat (r : ℝ) (hr : r ∈ Icc a d) (x : R.model.M) : b r x = B x :=
    hanchor r hr x
  have hfun (r : ℝ) (hr : r ∈ Icc a d) : b r = (B : R.model.M → ℝ) :=
    funext (hstat r hr)
  have hBlap (r : ℝ) (hr : r ∈ Icc a d) (x : R.model.M) :
      laplacian (LeviCivita (g r)) (g r) B x = 0 := by
    rw [← hfun r hr]
    exact hlap r hr x
  have hBunit (r : ℝ) (hr : r ∈ Icc a d) (x : R.model.M) :
      (g r).inner x (gradientFun (g r) B x) (gradientFun (g r) B x) = 1 := by
    rw [← hfun r hr]
    exact hunit r hr x
  obtain ⟨V, _, hpar, hdual, hgrad⟩ :=
    exists_common_parallel_unit_normal_of_harmonic_unit_coordinate hg (convex_Icc a d)
      hRic B a ha hBlap hBunit
  have hcoord (n : D.Carrier) (z : ℝ) : B (D.product (n, z)) = z := by
    rw [← hstat a ha, hcanonical]
    exact hDcoord n z
  have hflat : flatModelMetric ℝ = euclideanMetric (E := ℝ) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x w z
    rfl
  have hbase : Diffeomorph.pullbackMetricCross (g a) D.product =
      D.metric.prod (euclideanMetric (E := ℝ)) := by
    rw [hgₐ, D.pullback, hflat]
  have hp := pullbackMetric_family_eq_product_of_canonical_coordinate
    (fun r : Icc a d => g r) ⟨a, ha⟩ D.metric D.product B V hbase hcoord
    (hgrad a ha) (fun r x w => by rw [hpar r r.2 x]; rfl)
    (fun r x w => hdual r r.2 x w)
  let q := fun r => (Diffeomorph.pullbackMetricCross (g r) D.product).sliceFst 0
  have hprod (r : ℝ) (hr : r ∈ Icc a d) :
      Diffeomorph.pullbackMetricCross (g r) D.product =
        (q r).prod (euclideanMetric (E := ℝ)) := hp ⟨r, hr⟩
  refine ⟨D, hprod, ?_, ?_⟩
  · intro r hr n z
    exact (hstat r hr (D.product (n, z))).trans (hcoord n z)
  · let S := nativeWorldlineClosedSolution g a d had.le
    have hS := nativeWorldlineClosedSolution_isSolutionOn hg had (Subset.rfl)
    let P := SolutionOn.pullback S D.product
    have hP := hS.pullback S D.product
    exact isSolutionOn_sliceFst_of_prod_euclidean P hP hprod
end RicciFlow.VolumeDichotomy
