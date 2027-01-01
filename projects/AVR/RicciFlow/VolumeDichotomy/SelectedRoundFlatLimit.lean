/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClassifiedOrdinarySlice
import RicciFlow.VolumeDichotomy.SelectedOrdinaryRankOneFactor
import RicciFlow.VolumeDichotomy.OrdinaryProductThroughZero
import RicciFlow.VolumeDichotomy.TerminalSliceJetClosure

/-! # Classifying every slice through the original scalar-one center -/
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


/-- The earlier slices are round-flat by ancient three-dimensional rigidity.
Their positive-order jets vanish at the terminal time by smooth continuity.
The scalar-one anchor then supplies the missing full-slice bound at time zero,
so that the ordinary product extends across zero and rigidity applies there. -/
theorem round_flat_through_normalization_time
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
    (hCV : CohnVossenSurfaceStatement.{u})
    (x₀ : SliceManifold Z.limit.strictPast 0 4)
    (hx : metricScalarAt (SliceManifold.metric Z.limit.strictPast 0 4) x₀ = 1) :
    (∀ r ≤ (0 : ℝ),
      HasRoundSurfaceFlatPlaneRealization (SliceManifold.metric Z.limit.strictPast r 4)) ∧
    (∀ x, metricScalarAt (SliceManifold.metric Z.limit.strictPast 0 4) x = 1) ∧
    ∃ ε : ℝ, 0 < ε ∧ ε < h ∧
      ∀ s : Iio ε, ∃ hs' : (s : ℝ) < h,
        Z.split.HasOrdinarySpecifiedPastFactor hin Z.limit.compatible_charts ⟨s,hs'⟩ ε
          (η / 8^4 / 2) := by
  let F := Z.limit.strictPast
  have hκ : 0 < η / 8^4 / 2 := by positivity
  have hb := Z.scalar_bounded_on_negative_rank_one_slice hin hall hbounds hrank hex hη hvol hCV
  obtain ⟨_,C,_,hC,hchart⟩ := hbounds
  have htime := Z.forward_scalar_control hin Z.limit.compatible_charts hall
    (fun φ t ht x => (hchart φ t ht x).2)
  have hnegative (r : ℝ) (hr : r < 0) :
      HasRoundSurfaceFlatPlaneRealization (SliceManifold.metric F r 4) := by
    have hfactor := Z.split.ordinary_specified_past_factor_of_slice_bounds hin
      Z.limit.compatible_charts hall Z.intrinsic Z.strictPast_nonempty Z.cone hC.le htime hh.le
      ⟨r,hr⟩ hb (fun t ht => Z.regular_native_spatial_noncollapse hin hall hex hvol t (ht.trans hh))
    exact Z.split.round_flat_of_ordinary_rank_one_past hin Z.limit.compatible_charts hall
      Z.intrinsic Z.strictPast_nonempty Z.cone hC.le htime hh.le ⟨r,hr⟩ hb
      (fun t ht => hrank t (ht.trans hr.le)) hκ hfactor
  let : ConnectedSpace (SliceManifold F 0 4) :=
    (nativeSlice_complete_connected hin hall Z.intrinsic Z.strictPast_nonempty ⟨0,hh⟩).2
  have hS := sliceMetric_scalar_eq_one_at_terminal F ordConnected_Iio hin (b := 0) hh
    (by exact ⟨-1,by change -1 < h; linarith,by norm_num⟩) 4
    (fun t _ ht j x => (hnegative t ht).curvature_norms_zero j x) x₀ hx
  have hclosed (r : ℝ) (hr : r ≤ 0) : ∃ K : ℝ, ∀ y : SliceManifold F r 4,
      metricScalarAt (SliceManifold.metric F r 4) y ≤ K := by
    rcases hr.lt_or_eq with hlt | rfl
    · exact hb r hlt
    · exact ⟨1,fun y => (hS y).le⟩
  obtain ⟨ε,hε,hεh,hbounds',hfactor'⟩ := Z.split.exists_ordinary_factor_through_zero hin
    Z.limit.compatible_charts hall Z.intrinsic Z.strictPast_nonempty Z.cone hC.le htime hh
    (Z.regular_native_spatial_noncollapse hin hall hex hvol) hclosed
  refine ⟨?_,hS,ε,hε,hεh,fun s => ⟨s.2.trans hεh,hfactor' s⟩⟩
  intro r hr
  rcases hr.lt_or_eq with hlt | rfl
  · exact hnegative r hlt
  · exact Z.split.round_flat_of_ordinary_rank_one_past hin Z.limit.compatible_charts hall
      Z.intrinsic Z.strictPast_nonempty Z.cone hC.le htime hεh.le ⟨0,hε⟩ hbounds' hrank hκ
      (hfactor' ⟨0,hε⟩)

/-- The local model is forced on every selected original limit with a captured
scalar-normalized rank-one center, independently of the choice of diagonal. -/
theorem round_flat_of_normalized_rank_one_center
    (hin : (Iio h).Nontrivial)
    (hall : ∀ (t : Iio h) (y : Z.limit.strictPast.Slice t),
      Z.limit.strictPast.HasLocalDimension ⟨t, y⟩ 4)
    (hbounds : HasRegularCurvatureEstimates Z.limit.strictPast)
    (hfactor : Z.split.SmoothFactorGeometry hall Z.intrinsic)
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    {η : ℝ} (hη : 0 < η)
    (hvol : ∀ r < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn r) η)
    (hCV : CohnVossenSurfaceStatement.{u})
    (x₀ : SliceManifold Z.limit.strictPast 0 4)
    (hS : metricScalarAt (SliceManifold.metric Z.limit.strictPast 0 4) x₀ = 1)
    (hnorm : curvDerivNorm 0 (SliceManifold.metric Z.limit.strictPast 0 4) x₀ = 1) :
    ∀ r ≤ (0 : ℝ),
      HasRoundSurfaceFlatPlaneRealization (SliceManifold.metric Z.limit.strictPast r 4) := by
  have hseed : ambientRankUpToTwo (SliceManifold.metric Z.limit.strictPast 0 4) x₀ = 1 := by
    change rankUpToTwo (metricScalarAt _ _) (curvDerivNorm 0 _ _) = 1
    rw [hS,hnorm]
    norm_num [rankUpToTwo]
  have hpast (r : ℝ) (hr : r ≤ 0) :=
    Z.every_earlier_slice_rank_one hall hfactor hbounds x₀ hseed hr
  exact (Z.round_flat_through_normalization_time hin hall hbounds hpast hex hη hvol hCV x₀ hS).1

end SelectedScalarLimit
end RicciFlow.VolumeDichotomy
