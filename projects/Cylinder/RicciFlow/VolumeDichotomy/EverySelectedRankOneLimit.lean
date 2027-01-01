/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Proposition22

/-! # Every compatible selected closed limit of the prescribed rank-one sequence -/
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

set_option maxHeartbeats 1000000 in
-- The fixed chart, selected diagonal and native slice use dependent metric families.
/-- Given any admissible centered smooth comparison patch and any selected
closed limit on its same rows with retained jets and positive center-capture
radius, its entire time-zero slice is locally round-flat. Its ordinary ancient
three-factor has the normalized fixed-cylinder realization. The geometric
limit and chart here are universally quantified. -/
theorem every_selected_rank_one_limit_is_normalized
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (hLu : PengLuConjugateKernelCompactness E M N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hline : ClosedFourDimensionalStrongLimitLine E N)
    (hcodim : ClosedFourDimensionalSingularDimension E N)
    (hsmooth : ClosedFourDimensionalRegularSliceComparison E N)
    (hgeometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedTangentGeometryStatement E N)
    (hcharts : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedLimitRegularSliceExistenceStatement E N)
    (hCMZ : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      CMZInteriorRescalingStatement (E := E) (N := N))
    (hCN : CarrilloNiFourDimensionalStatement.{u})
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    (hCV : CohnVossenSurfaceStatement.{u})
    (v : ℕ → ScalarSectionalFrame g f) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Tendsto (fun n => (v n).matrix) atTop (𝓝 A))
    (hf : Tendsto (fun n => f (v n).center) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center) atTop (𝓝 0))
    (hrank : A.rank = 1) {m H r R h R₀ : ℝ} (hm : 0 < m)
    (hfloor : ∀ y, m ≤ metricScalarAt g y) (hH : 0 < H) (hsmall : H < m / 4)
    (hh : 0 < h) (hdepth : h < H / 2) (hR₀ : 0 < R₀)
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (v n).scalar_pos)
      (fun n => (v n).center) (-H) H (by linarith only [hH]) r R)
    (Z : SelectedScalarLimit W (fun y t => κ y t) (fun n => (v (c.seq n)).center)
      (fun n => (v (c.seq n)).scalar_pos) hh
      (fun n => by linarith only [hm, hfloor (v (c.seq n)).center, hdepth, hsmall])
      R₀ (fun n C i => W.retainsScalarCurvatureJets n i C (v (c.seq n)).scalar_pos h)) :
    HasRoundSurfaceFlatPlaneRealization (SliceManifold.metric Z.limit.strictPast 0 4) ∧
      ∃ κ' : ℝ, 0 < κ' ∧ ∀ hin : (Iio h).Nontrivial, Z.HasNormalizedRoundAncientFactor hin κ' := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have hall := Z.all_times_four_regular_of_future_continuous hdim hsmooth hgeometry hcharts hCMZ hCN
  have hfactor := Z.split.smoothFactorGeometry_of_ambient_cone hall Z.intrinsic Z.cone
  have hbounds := original_regular_curvature_controls W hdim hzero κ hcompare hreg hexclude hsmooth
    hm hfloor hH hsmall hh hdepth (fun n => (v n).center) hf hq c Z
  obtain ⟨y⟩ := Z.strictPast_nonempty ⟨0,hh⟩
  obtain ⟨x,k,hk,hS,hjets⟩ := Z.original_center_curvature_norms hex hR₀
    (Z.further.mono fun _ hi => hi.2) y (hall _)
  have hlim := (rank_one_derivatives_of_zero_avr W hdim hzero κ hcompare hreg hexclude
    hvol hLu hmin hline hcodim hsmooth hgeometry hcharts hCMZ hCN hex hCV v hA hrank hf hq).2.1
  let G := SliceManifold.metric Z.limit.strictPast 0 4
  have hlim' := (hlim.comp c.seq_strict.tendsto_atTop).comp hk.tendsto_atTop
  have hnorm : curvDerivNorm 0 G x = 1 := by
    apply tendsto_nhds_unique (hjets 0)
    simpa only [localSignScaledMetric,zero_div,scalarCanonicalMetric,canonicalMetricFamily_zero,
      Function.comp_def] using hlim'
  have hseed : ambientRankUpToTwo G x = 1 := by
    change rankUpToTwo (metricScalarAt G x) (curvDerivNorm 0 G x) = 1
    rw [show metricScalarAt G x = 1 from hS,hnorm]
    norm_num [rankUpToTwo]
  have hpast (t : ℝ) (ht : t ≤ 0) (w : SliceManifold Z.limit.strictPast t 4) :=
    Z.every_earlier_slice_rank_one hall hfactor hbounds x hseed ht w
  let hi : (Iio h).Nontrivial :=
    ⟨h-1,by change h-1<h; linarith only,h-2,by change h-2<h; linarith only,by linarith only⟩
  obtain ⟨η,hη,hvol'⟩ := hvol
  refine ⟨(Z.round_flat_through_normalization_time hi hall hbounds hpast hex hη hvol'
    hCV x hS).1 0 le_rfl,η / 8^4 / 2,by positivity,?_⟩
  intro hin
  exact Z.exists_fixed_normalized_round_ancient_factor hin hall hbounds hpast hex hη hvol' hCV x hS

end RicciFlow.VolumeDichotomy
