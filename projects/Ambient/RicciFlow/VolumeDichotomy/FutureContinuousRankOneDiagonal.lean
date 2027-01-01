/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.FutureContinuousAllTimeRegularFactor
import RicciFlow.VolumeDichotomy.OriginalCenterCurvatureJets
import RicciFlow.VolumeDichotomy.SectionalLimitsNonnegative
import RicciFlow.VolumeDichotomy.SelectedRankOnePast
import RicciFlow.VolumeDichotomy.CenteredRankOneNormalization

/-! # The prescribed rank-one escaping sequence on the specified three-dimensional factor -/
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

/-- One actual closed-flow diagonal realizes the prescribed escaping rank-one
matrix sequence. It carries complete specified spatial factors, positive rank
one everywhere through time zero, and all original curvature jets at one center. -/
theorem exists_original_rank_one_diagonal_of_future_continuous_zero_avr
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
    (v : ℕ → ScalarSectionalFrame g f) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Tendsto (fun n => (v n).matrix) atTop (𝓝 A)) (hrank : A.rank = 1)
    (hf : Tendsto (fun n => f (v n).center) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center) atTop (𝓝 0)) :
    ∃ (l : ℕ → ℕ), StrictMono l ∧
    ∃ h : ℝ, ∃ hh : 0 < h,
    ∃ hs : ∀ n, h ≤ metricScalarAt g (v (l n)).center / 2,
    ∃ R₀ : ℝ, 0 < R₀ ∧
    ∃ Z : SelectedScalarLimit W (fun y t => κ y t) (fun n => (v (l n)).center)
      (fun n => (v (l n)).scalar_pos) hh hs R₀
      (fun n C i => W.retainsScalarCurvatureJets n i C (v (l n)).scalar_pos h),
    ∃ hall : ∀ (t : Iio h) (y : Z.limit.strictPast.Slice t),
        Z.limit.strictPast.HasLocalDimension ⟨t, y⟩ 4,
      Z.split.SmoothFactorGeometry hall Z.intrinsic ∧
      HasRegularCurvatureEstimates Z.limit.strictPast ∧
      (∀ t ≤ (0 : ℝ), ∀ x : SliceManifold Z.limit.strictPast t 4,
        ambientRankUpToTwo (SliceManifold.metric Z.limit.strictPast t 4) x = 1 ∧
          0 < metricScalarAt (SliceManifold.metric Z.limit.strictPast t 4) x) ∧
      ∃ (x : SliceManifold Z.limit.strictPast 0 4) (k : ℕ → ℕ), StrictMono k ∧
        metricScalarAt (SliceManifold.metric Z.limit.strictPast 0 4) x = 1 ∧
        ∀ j : ℕ, Tendsto (fun i => curvDerivNorm j
          (scalarBlowupMetric hn (v (l (k i))).scalar_pos 0) (v (l (k i))).center) atTop
            (𝓝 (curvDerivNorm j (SliceManifold.metric Z.limit.strictPast 0 4) x)) := by
  let x := fun n => (v n).center
  have hpos := horizontalSectionalLimits_posSemidef hn hdim hzero κ hcompare hreg hexclude hvol
    (mem_sectionalClusterSet_iff.mpr ⟨v,hf,hq,hA⟩)
  obtain ⟨m,hm,hfloor,H,r,R,hH,hsmall,hr,hR,c,N₀,_,h,hh,hdepth,R₀,hR₀,hD⟩ :=
    exists_all_times_regular_diagonal_of_future_continuous_zero_avr W hdim hzero κ hcompare hreg
      hexclude hvol hLu hmin hline hcodim hsmooth hgeometry hcharts hCMZ hCN x hf hq
  let z := fun n => x (c.seq n)
  let hp := fun n => hm.trans_le (hfloor (z n))
  have hs (n : ℕ) : h ≤ metricScalarAt g (z n) / 2 := by linarith [hfloor (z n)]
  let test := fun n C i => W.retainsScalarCurvatureJets n i C (hp n) h
  obtain ⟨Z,hall,hfactor⟩ := hD test (fun n C hC =>
    W.eventually_retainsScalarCurvatureJets n hC (hp n) hh (hs n))
  have hn₀ := N₀.center_norm_eq_one_of_rank_one hn hdim v hA hpos hrank hf hH c
  have hlim := c.center_norm_tendsto hn x (fun n => hm.trans_le (hfloor (x n))) ⟨by linarith,hH.le⟩
  rw [hn₀] at hlim
  let t : Iio h := ⟨0,hh⟩
  obtain ⟨y⟩ := Z.strictPast_nonempty t
  have hj := Z.further.mono (fun _ hi => hi.2)
  obtain ⟨u,k,hk,hS,hjets⟩ := Z.original_center_curvature_norms hex hR₀ hj y (hall _)
  let G := SliceManifold.metric Z.limit.strictPast 0 4
  have hS' : metricScalarAt G u = 1 := hS
  have hnorm : curvDerivNorm 0 G u = 1 :=
    tendsto_nhds_unique (hjets 0) (hlim.comp hk.tendsto_atTop)
  have hseed : ambientRankUpToTwo G u = 1 := by
    change rankUpToTwo (metricScalarAt G u) (curvDerivNorm 0 G u) = 1
    rw [hS',hnorm]
    norm_num [rankUpToTwo]
  have hbounds := original_regular_curvature_controls W hdim hzero κ hcompare hreg hexclude hsmooth
    hm hfloor hH hsmall hh hdepth x hf hq c Z
  refine ⟨c.seq,c.seq_strict,h,hh,hs,R₀,hR₀,Z,hall,hfactor,hbounds,?_,u,k,hk,hS',?_⟩
  · intro s hs' w
    exact Z.every_earlier_slice_rank_one hall hfactor hbounds u hseed hs' w
  · intro j
    exact hjets j

end RicciFlow.VolumeDichotomy
