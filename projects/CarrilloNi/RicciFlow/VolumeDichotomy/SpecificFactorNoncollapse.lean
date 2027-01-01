/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedScalarLimit
import RicciFlow.VolumeDichotomy.SplitRegularSliceFactors
import RicciFlow.VolumeDichotomy.SpatialDiffeomorphFactorNoncollapse
import RicciFlow.VolumeDichotomy.RegularSliceCurvatureOperator
import RicciFlow.VolumeDichotomy.SpecificFactorCurvature

/-! # Curvature sign and scalar noncollapse on the specified three-dimensional factor -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.CheegerGromovCompactness
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

attribute [local instance] SpecificMetricThreeFactor.metricSpace SpecificMetricThreeFactor.charted
  SpecificMetricThreeFactor.smooth SpecificMetricThreeFactor.sigmaCompact

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {W : CandidateCanonicalLimitWitness (N := N) g f hn o} {μ : M → ℝ → Measure M}
  {p : ℕ → M} {hp : ∀ n, 0 < metricScalarAt g (p n)}
  {h : ℝ} {hh : 0 < h} {hs : ∀ n, h ≤ metricScalarAt g (p n) / 2} {R : ℝ}
  {extra : ℕ → Set M → ℕ → Prop}

namespace SelectedScalarLimit
variable (Z : SelectedScalarLimit W μ p hp hh hs R extra)

set_option backward.isDefEq.respectTransparency true in
/-- Each specified complete three-manifold on a regular slice inherits the
whole curvature-operator inequality and the same positive noncollapse constant. -/
theorem specific_factor_noncollapse_and_cone
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N) {η : ℝ}
    (hnc : ∀ s < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn s) η)
    (t : Iio h) (y : Z.split.factor.Slice t)
    (hreg : ∀ z : Z.limit.strictPast.Slice t, Z.limit.strictPast.HasLocalDimension ⟨t, z⟩ 4) :
    let B := splitRegularSliceRealization Z.split t y hreg (Z.intrinsic _)
    ∀ D : SpecificMetricThreeFactor B.model.metric (Z.split.factor.Slice t),
      SpatialScalarNoncollapse D.metric (η / 8^4 / 2) ∧ ∀ x : D.Carrier,
        metricAlgebraicCurvatureTensorAt D.metric x ∈
          algebraicCurvatureOperatorNonnegativeCone := by
  intro B D
  let y' := Z.split.identify t (WithLp.toLp 2 (y,0))
  have hB := Z.spatial_noncollapse hex hnc t.2 y' hreg
  refine ⟨D.noncollapse (by simp) hB,?_⟩
  intro x
  have hcone := sliceMetric_cone_of_regular_charts Z.limit.strictPast ordConnected_Iio
    (show (Iio h).Nontrivial from
      ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩) t 4
    (fun φ ht => Z.cone φ t ht) (D.product (x,0))
  exact D.cone x hcone

end SelectedScalarLimit
end RicciFlow.VolumeDichotomy
