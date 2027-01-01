/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PublishedCohnVossen
import RicciFlow.VolumeDichotomy.RankOneSurfaceSplitting
import RicciFlow.VolumeDichotomy.SpatialCoverNoncollapse
import RicciFlow.VolumeDichotomy.SpatialDiffeomorphFactorNoncollapse
import RicciFlow.VolumeDichotomy.SurfaceProductScalarBound

/-! Actual rank-one slice boundedness. The parallel kernel constructs a
complete positive surface product on the genuine universal cover. Actual
spatial noncollapse and the actual scalar differential estimate descend to
that surface, and Cohn--Vossen gives finite total curvature. The compact
surface case uses continuity. No bounded-curvature or scalar-bound premise
is introduced. Reference: Chow--Lu--Ni, *Hamilton's Ricci Flow*,
GSM77/tex/chapters/chapter9.tex, equation `yah Cohn Vossen`. -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover
open scoped Manifold ContDiff Topology ENNReal
universe uH uM
namespace RicciFlow.VolumeDichotomy
variable {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
  [I.Boundaryless]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

section Product
variable [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]
  [SecondCountableTopology M]

/-- A complete positive surface factor on the actual cover yields a scalar
bound on the original slice from actual differential/noncollapse estimates. -/
theorem scalar_bounded_of_surface_product_control
    (g : SmoothRiemannianMetric I M) (P : GlobalSurfaceProductSplitting g)
    {η κ : ℝ} (hη : 2 ≤ η) (hκ : 0 < κ)
    (hgrad : SpatialScalarDifferentialBound g η) (hnc : SpatialScalarNoncollapse g κ)
    (hpositive :
      let _ : TopologicalSpace P.N := P.topologyN
      let _ : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) P.N := P.chartedN
      let _ : IsManifold 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) ∞ P.N := P.manifoldN
      let _ : T2Space P.N := P.t2N
      ∀ y : P.N, 0 < metricScalarAt P.metricN y)
    (hCV : CohnVossenSurfaceStatement.{uM}) :
    ∃ B : ℝ, ∀ x, metricScalarAt g x ≤ B := by
  classical
  let _ : TopologicalSpace P.N := P.topologyN
  let _ : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) P.N := P.chartedN
  let _ : IsManifold 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) ∞ P.N := P.manifoldN
  let _ : IsManifold 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) 1 P.N :=
    IsManifold.of_le (n := ∞) (by decide)
  let _ : T2Space P.N := P.t2N
  let _ : SigmaCompactSpace P.N := P.sigmaN
  let _ : ConnectedSpace P.N := P.connectedN
  let _ : T2Space (TangentBundle 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) P.N) :=
    inferInstance
  have hncCov := SpatialScalarNoncollapse.universalCover g hnc
  have hncN : SpatialScalarNoncollapse P.metricN (κ/2) :=
    spatialScalarNoncollapse_of_diffeomorph_product_flat_real (liftedMetric g) P.metricN
      P.F (P.pullbackMetric_eq_prod g)
      (by simp [DifferentialGeometry.Topology.Morse.MorseModel]) hncCov
  have hgradCov := SpatialScalarDifferentialBound.universalCover g hgrad
  have hgradP := SpatialScalarDifferentialBound.pullbackMetricCross (liftedMetric g) P.F hgradCov
  rw [P.pullbackMetric_eq_prod g] at hgradP
  have hflat : flatModelMetric ℝ = euclideanMetric (E := ℝ) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rfl
  rw [hflat] at hgradP
  have hgradN := SpatialScalarDifferentialBound.factor_of_product_real P.metricN hgradP
  let pN : P.N := Classical.choice (inferInstance : Nonempty P.N)
  obtain ⟨B,hB⟩ := surface_scalar_bounded_of_cohnVossen P.metricN P.completeN
    hη (half_pos hκ) hpositive hgradN hncN hCV pN
  exact ⟨B,scalar_bounded_of_global_surface_product g P B hB⟩
end Product

/-- Actual rank-one nonnegative curvature, a parallel kernel, all-scale
spatial noncollapse and the actual scalar differential estimate force scalar
boundedness on a complete three-dimensional slice. The only published input
is the general noncompact Cohn--Vossen surface theorem. -/
theorem rankOne_slice_scalar_bounded_of_scalar_differential
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hpositive : ∀ x, ∀ a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      0 ≤ (twoFormMetricData g x).inner
        (curvatureOperatorEndomorphismAt g x (metricAlgebraicCurvatureTensorAt g x) a) a)
    (hrank : ∀ x, Module.finrank ℝ
      (curvatureOperatorImageAt g x (metricAlgebraicCurvatureTensorAt g x)) = 1)
    (hkernel : IsParallelContinuousAlternatingSubmoduleFamily g
      (fun x => curvatureOperatorKernelAt g x (metricAlgebraicCurvatureTensorAt g x)))
    {κ : ℝ} (hκ : 0 < κ) (hnc : SpatialScalarNoncollapse g κ)
    {η : ℝ} (hη : 2 ≤ η) (hgrad : SpatialScalarDifferentialBound g η)
    (hCV : CohnVossenSurfaceStatement.{uM}) :
    ∃ B : ℝ, ∀ x, metricScalarAt g x ≤ B := by
  classical
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  let _ : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := I)
  let _ : Inhabited M := ⟨Classical.choice (inferInstance : Nonempty M)⟩
  let _ : SecondCountableTopology H := I.secondCountableTopology
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨S,P,-,-,-,hSP⟩ := rankOne_hasCurvatureSurfaceProductSplitting
    g hg hpositive hrank hkernel
  exact scalar_bounded_of_surface_product_control g P hη hκ hgrad hnc hSP hCV


/-- Actual rank-one nonnegative curvature, a parallel kernel, all-scale
spatial noncollapse and the actual first-curvature-jet estimate force scalar
boundedness on a complete three-dimensional slice. The only published input
is the general noncompact Cohn--Vossen surface theorem. -/
theorem rankOne_slice_scalar_bounded
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hpositive : ∀ x, ∀ a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      0 ≤ (twoFormMetricData g x).inner
        (curvatureOperatorEndomorphismAt g x (metricAlgebraicCurvatureTensorAt g x) a) a)
    (hrank : ∀ x, Module.finrank ℝ
      (curvatureOperatorImageAt g x (metricAlgebraicCurvatureTensorAt g x)) = 1)
    (hkernel : IsParallelContinuousAlternatingSubmoduleFamily g
      (fun x => curvatureOperatorKernelAt g x (metricAlgebraicCurvatureTensorAt g x)))
    {κ : ℝ} (hκ : 0 < κ) (hnc : SpatialScalarNoncollapse g κ)
    (C : ℝ) (hRm : ∀ x, curvDerivNorm 1 g x ≤ C * (metricScalarAt g x) ^ ((3 : ℝ) / 2))
    (hCV : CohnVossenSurfaceStatement.{uM}) :
    ∃ B : ℝ, ∀ x, metricScalarAt g x ≤ B := by
  have hpos : ∀ x, 0 < metricScalarAt g x := fun x =>
    metricScalarAt_pos_of_curvatureOperator_rank_one g x (hpositive x) (hrank x)
  exact rankOne_slice_scalar_bounded_of_scalar_differential g hg hpositive hrank hkernel
    hκ hnc (le_max_left _ _) (spatialScalarDifferentialBound_of_curvDerivNorm g C hpos hRm) hCV

end RicciFlow.VolumeDichotomy
