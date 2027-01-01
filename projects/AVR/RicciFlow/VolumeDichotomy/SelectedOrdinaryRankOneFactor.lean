/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.BoundedRankOneAncientSlice
import RicciFlow.VolumeDichotomy.OrdinarySpecifiedPastFactor
import RicciFlow.VolumeDichotomy.SelectedRankOnePast

/-! # The fixed complete ordinary factor on the past of the original selected limit -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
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

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {W : CandidateCanonicalLimitWitness (N := N) g f hn o} {μ : M → ℝ → Measure M}
  {p : ℕ → M} {hp : ∀ n, 0 < metricScalarAt g (p n)}
  {h : ℝ} {hh : 0 < h} {hs : ∀ n, h ≤ metricScalarAt g (p n) / 2} {R : ℝ}
  {extra : ℕ → Set M → ℕ → Prop}

namespace SelectedScalarLimit
variable (Z : SelectedScalarLimit W μ p hp hh hs R extra)


/-- Spatial noncollapse of the selected entire native slice, at every interior time. -/
theorem regular_native_spatial_noncollapse
    (hin : (Iio h).Nontrivial)
    (hall : ∀ (t : Iio h) (y : Z.limit.strictPast.Slice t),
      Z.limit.strictPast.HasLocalDimension ⟨t, y⟩ 4)
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    {η : ℝ}
    (hvol : ∀ r < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn r) η)
    (r : ℝ) (hr : r < h) :
    let _ := SliceManifold.sigmaCompactSpace (F := Z.limit.strictPast) (t := r) (n := 4)
        ordConnected_Iio hin
    SpatialScalarNoncollapse (SliceManifold.metric Z.limit.strictPast r 4) (η / 8^4) := by
  obtain ⟨x⟩ := Z.strictPast_nonempty ⟨r,hr⟩
  exact Z.spatial_noncollapse hex hvol hr x (hall _)

/-- The complete native slice at each strictly negative time has bounded scalar. -/
theorem scalar_bounded_on_negative_rank_one_slice
    (hin : (Iio h).Nontrivial)
    (hall : ∀ (t : Iio h) (y : Z.limit.strictPast.Slice t),
      Z.limit.strictPast.HasLocalDimension ⟨t, y⟩ 4)
    (hbounds : HasRegularCurvatureEstimates Z.limit.strictPast)
    (hrank : ∀ r ≤ (0 : ℝ), ∀ x : SliceManifold Z.limit.strictPast r 4,
      ambientRankUpToTwo (SliceManifold.metric Z.limit.strictPast r 4) x = 1 ∧
        0 < metricScalarAt (SliceManifold.metric Z.limit.strictPast r 4) x)
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    {η : ℝ} (hη : 0 < η)
    (hvol : ∀ r < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn r) η)
    (hCV : CohnVossenSurfaceStatement.{u}) (r : ℝ) (hr : r < 0) :
    ∃ B : ℝ, ∀ y : SliceManifold Z.limit.strictPast r 4,
      metricScalarAt (SliceManifold.metric Z.limit.strictPast r 4) y ≤ B := by
  exact Z.split.scalar_bounded_at_start_of_rank_one_window hin Z.limit.compatible_charts hall
      Z.intrinsic Z.strictPast_nonempty Z.cone hbounds hr hh
      (fun t ht => hrank t ht.2) (by positivity : 0 < η / 8^4)
      (Z.regular_native_spatial_noncollapse hin hall hex hvol r (hr.trans hh)) hCV

/-- Starting from the selected closed diagonal and its propagated positive
rank, construct one ordinary complete three-dimensional Ricci flow on all
negative times, with the original noncollapse constant decreased by a fixed factor. -/
theorem ordinary_specified_factor_on_negative_times
    (hin : (Iio h).Nontrivial)
    (hall : ∀ (t : Iio h) (y : Z.limit.strictPast.Slice t),
      Z.limit.strictPast.HasLocalDimension ⟨t, y⟩ 4)
    (hbounds : HasRegularCurvatureEstimates Z.limit.strictPast)
    (hrank : ∀ r ≤ (0 : ℝ), ∀ x : SliceManifold Z.limit.strictPast r 4,
      ambientRankUpToTwo (SliceManifold.metric Z.limit.strictPast r 4) x = 1 ∧
        0 < metricScalarAt (SliceManifold.metric Z.limit.strictPast r 4) x)
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    {η : ℝ} (hη : 0 < η)
    (hvol : ∀ r < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn r) η)
    (hCV : CohnVossenSurfaceStatement.{u}) (s : Iio (0 : ℝ)) :
    Z.split.HasOrdinarySpecifiedPastFactor hin Z.limit.compatible_charts
      ⟨s,s.2.trans hh⟩ 0 (η / 8^4 / 2) := by
  have hb := Z.scalar_bounded_on_negative_rank_one_slice hin hall hbounds hrank hex hη hvol hCV
  obtain ⟨_,C,_,hC,hchart⟩ := hbounds
  exact Z.split.ordinary_specified_past_factor_of_slice_bounds hin Z.limit.compatible_charts
    hall Z.intrinsic Z.strictPast_nonempty Z.cone hC.le
    (Z.forward_scalar_control hin Z.limit.compatible_charts hall
      (fun φ t ht x => (hchart φ t ht x).2))
    hh.le s hb (fun t ht => Z.regular_native_spatial_noncollapse hin hall hex hvol t (ht.trans hh))

end SelectedScalarLimit
end RicciFlow.VolumeDichotomy
