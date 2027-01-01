/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCanonicalRoundCapture
import RicciFlow.VolumeDichotomy.SelectedConcentratedCenterAndNoncollapse
import RicciFlow.VolumeDichotomy.SelectedRoundFlatLimit
import RicciFlow.VolumeDichotomy.NativeRoundCylinderFamily
import RicciFlow.VolumeDichotomy.NormalizedRoundCylinderFamily

import RicciFlow.VolumeDichotomy.CoordinatedOrdinaryFactor
import RicciFlow.VolumeDichotomy.NativeSpecifiedZeroLevel

/-! # One fixed normalized round ancient family on the original selected factor -/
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


attribute [local instance] SpecificMetricThreeFactor.metricSpace SpecificMetricThreeFactor.charted
  SpecificMetricThreeFactor.smooth SpecificMetricThreeFactor.sigmaCompact
set_option maxHeartbeats 800000 in
-- The identification compares three manifold models and the native metric slice.
/-- The selected rank-one scalar-normalized limit has one complete specified
three-factor carrying an actual native Ricci flow through zero. One fixed
surjective round-cylinder local isometry realizes its entire ancient family,
with the exact sphere scale 2(1-t). Actual native slice product maps remain
visible at every time of the ordinary interval. -/
theorem normalized_round_factor_and_zero_slice_of_concentrated_exhaustion
    (hin : (Iio h).Nontrivial)
    (hall : ∀ (t : Iio h) (y : Z.limit.strictPast.Slice t),
      Z.limit.strictPast.HasLocalDimension ⟨t, y⟩ 4)
    (hbounds : HasRegularCurvatureEstimates Z.limit.strictPast)
    (hrank : ∀ r ≤ (0 : ℝ), ∀ x : SliceManifold Z.limit.strictPast r 4,
      ambientRankUpToTwo (SliceManifold.metric Z.limit.strictPast r 4) x = 1 ∧
        0 < metricScalarAt (SliceManifold.metric Z.limit.strictPast r 4) x)
    (hex : ClosedConcentratedRegularSliceExhaustion E N)
    {η : ℝ} (hη : 0 < η)
    (hvol : ∀ r < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn r) η)
    (hCV : CohnVossenSurfaceStatement.{u})
    (x₀ : SliceManifold Z.limit.strictPast 0 4)
    (hx : metricScalarAt (SliceManifold.metric Z.limit.strictPast 0 4) x₀ = 1) :
    HasRoundSurfaceFlatPlaneRealization (SliceManifold.metric Z.limit.strictPast 0 4) ∧
      Z.HasNormalizedRoundAncientFactor hin (η / 8^4 / 2) := by
  let F := Z.limit.strictPast
  have hκ : 0 < η / 8^4 / 2 := by positivity
  have noncollapse (r : ℝ) (hr : r < h) :
      let := SliceManifold.sigmaCompactSpace (F := F) (t := r) (n := 4) ordConnected_Iio hin
      SpatialScalarNoncollapse (SliceManifold.metric F r 4) (η / 8^4) := by
    obtain ⟨y⟩ := Z.strictPast_nonempty ⟨r,hr⟩
    exact Z.spatial_noncollapse_of_concentrated_exhaustion hex hvol hr y (hall _)
  have hb (r : ℝ) (hr : r < 0) : ∃ K : ℝ, ∀ y : SliceManifold F r 4,
      metricScalarAt (SliceManifold.metric F r 4) y ≤ K :=
    Z.split.scalar_bounded_at_start_of_rank_one_window hin Z.limit.compatible_charts hall
      Z.intrinsic Z.strictPast_nonempty Z.cone hbounds hr hh (fun t ht => hrank t ht.2)
      (by positivity : 0 < η / 8^4) (noncollapse r (hr.trans hh)) hCV
  obtain ⟨_, C, _, hC, hchart⟩ := hbounds
  have htime := Z.forward_scalar_control hin Z.limit.compatible_charts hall
    (fun φ t ht x => (hchart φ t ht x).2)
  have negative (r : ℝ) (hr : r < 0) :
      HasRoundSurfaceFlatPlaneRealization (SliceManifold.metric F r 4) := by
    have factor := Z.split.ordinary_specified_past_factor_of_slice_bounds hin
      Z.limit.compatible_charts hall Z.intrinsic Z.strictPast_nonempty Z.cone hC.le htime hh.le
      ⟨r,hr⟩ hb (fun t ht => noncollapse t (ht.trans hh))
    exact Z.split.round_flat_of_ordinary_rank_one_past hin Z.limit.compatible_charts hall
      Z.intrinsic Z.strictPast_nonempty Z.cone hC.le htime hh.le ⟨r,hr⟩ hb
      (fun t ht => hrank t (ht.trans hr.le)) hκ factor
  let : ConnectedSpace (SliceManifold F 0 4) :=
    (nativeSlice_complete_connected hin hall Z.intrinsic Z.strictPast_nonempty ⟨0,hh⟩).2
  have hS := sliceMetric_scalar_eq_one_at_terminal F ordConnected_Iio hin (b := 0) hh
    (by exact ⟨-1,by change -1 < h; linarith,by norm_num⟩) 4
    (fun t _ ht j x => (negative t ht).curvature_norms_zero j x) x₀ hx
  have hclosed (r : ℝ) (hr : r ≤ 0) : ∃ K : ℝ,
      ∀ y : SliceManifold Z.limit.strictPast r 4,
        metricScalarAt (SliceManifold.metric Z.limit.strictPast r 4) y ≤ K := by
    rcases hr.lt_or_eq with hlt | rfl
    · exact hb r hlt
    · exact ⟨1, fun y => (hS y).le⟩
  obtain ⟨ε, hε, hεh, hscalar, hfactor⟩ := Z.split.exists_ordinary_factor_through_zero hin
    Z.limit.compatible_charts hall Z.intrinsic Z.strictPast_nonempty Z.cone hC.le htime hh
    noncollapse hclosed
  refine ⟨Z.split.round_flat_of_ordinary_rank_one_past hin Z.limit.compatible_charts hall
    Z.intrinsic Z.strictPast_nonempty Z.cone hC.le htime hεh.le ⟨0,hε⟩ hscalar hrank hκ
    (hfactor ⟨0,hε⟩), ?_⟩
  obtain ⟨D, hflow, hcomplete, hRC, hslab, hprod, hjets⟩ :=
    Z.split.coordinated_rank_one_ordinary_past_curvature_data hin Z.limit.compatible_charts hall
      Z.intrinsic Z.strictPast_nonempty Z.cone hC.le htime hεh.le ⟨0, hε⟩ hscalar
      (Iic 0) (fun r _ hr => hrank r hr) (hfactor ⟨0, hε⟩)
  let G := SliceManifold.flowBoxMetric ordConnected_Iio hin Z.limit.compatible_charts
    (⊤ : TopologicalSpace.Opens (SliceManifold Z.limit.strictPast 0 4))
  let q := fun r => (Diffeomorph.pullbackMetricCross (G r) D.product).sliceFst 0
  let : ConnectedSpace D.Carrier := D.connected
  obtain ⟨o⟩ := (inferInstance : Nonempty D.Carrier)
  have hbs (l b : ℝ) (hb₀ : b ≤ 0) : ∃ K : ℝ, ∀ t ∈ Icc l b, ∀ y,
      metricScalarAt (q t) y ≤ K := by
    by_cases hlb : l ≤ b
    · exact hslab l b hlb (hb₀.trans_lt hε)
    · exact ⟨0, fun _ ht => (hlb (ht.1.trans ht.2)).elim⟩
  obtain ⟨T, hT, φ, hφ, hsur, hfamily⟩ :=
    exists_fixed_local_roundCylinder_of_native_ancient_rankOne q hflow hε o
      (fun r hr => (hcomplete r (hr.trans_lt hε)).1)
      (fun r hr y => (hRC r (hr.trans_lt hε) hr y).2)
      (fun r hr y => (hRC r (hr.trans_lt hε) hr y).1) hbs hκ
      (fun r hr => (hcomplete r (hr.trans_lt hε)).2)
  obtain ⟨n, hnS, _⟩ := hjets 0 hε x₀
  have hn : metricScalarAt (q 0) n = 1 := hnS.symm.trans hx
  have hTone := roundCylinder_extinction_time_eq_one (q 0) hT φ hφ hsur
    (hfamily 0 le_rfl) n hn
  subst T
  refine ⟨ε,hε,hεh,D,hflow,hcomplete,?_,φ,hφ,hsur,hfamily⟩
  intro r hr
  let t : Iio h := ⟨r,hr.trans hεh⟩
  obtain ⟨Φ,hΦ,hcoord⟩ := hprod r hr
  obtain ⟨p₀⟩ := Z.strictPast_nonempty t
  exact ⟨Φ,hΦ,hcoord,Z.split.exists_native_specified_zero_level_equiv hin t p₀ (hall t)
    (Z.intrinsic t) (q r) Φ hΦ hcoord⟩

end SelectedScalarLimit
end RicciFlow.VolumeDichotomy
