/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedConcentratedOriginalCenterJets
import RicciFlow.VolumeDichotomy.SelectedConcentratedNormalizedRoundFactor
import RicciFlow.VolumeDichotomy.ClosedCanonicalRoundCapture
import RicciFlow.VolumeDichotomy.ConcentratedClosedCanonicalPoleCoverAllTimes
import RicciFlow.VolumeDichotomy.ConcentratedClosedCanonicalSelectedJets
import RicciFlow.VolumeDichotomy.PengLuCompactnessTheorem
import RicciFlow.VolumeDichotomy.ConcentratedRegularSliceComparison

/-! # Capturing the normalized rank-one diagonal with one canonical heat coordinate -/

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

/-- A canonical scalar chart captures the prescribed rank-one limit. Its centered
potential line gives norm one at the same point where the closed charts recover all
jets. Propagation and the complete three-dimensional classification then give the
fixed round-cylinder family. -/
theorem normalized_round_diagonal_of_concentrated_exhaustion
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hline : ClosedFourDimensionalStrongLimitLine E N)
    (hcovers : ClosedTerminalPoleSingularCoverStatement E N)
    (hsmooth : ClosedConcentratedRegularSliceComparison E N)
    (hgeometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedTangentGeometryStatement E N)
    (hCMZ : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      CMZInteriorRescalingStatement (E := E) (N := N))
    (hCN : CarrilloNiFourDimensionalStatement.{u})
    (hex : ClosedConcentratedRegularSliceExhaustion E N)
    (hCV : CohnVossenSurfaceStatement.{u})
    (v : ℕ → ScalarSectionalFrame g f) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Tendsto (fun n => (v n).matrix) atTop (𝓝 A))
    (hf : Tendsto (fun n => f (v n).center) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center) atTop (𝓝 0))
    (hpos : A.PosSemidef) (hrank : A.rank = 1) :
    HasNormalizedRoundScalarDiagonal W (fun y t => κ y t) v := by
  let x := fun n => (v n).center
  obtain ⟨m,hm,hfloor,H,r,R,hH,hsmall,_hr,_hR,c,h,hh,hdepth,R₀,hR₀,hD⟩ :=
    exists_all_times_regular_diagonal_of_pole_covers_concentrated W hdim hzero κ
      hcompare h17 hexclude (pengLu_conjugate_kernel_compactness E M N) hmin hline hcovers
      hsmooth hgeometry hCMZ hCN x hf hq
  obtain ⟨L⟩ := centeredPotentialLineExtraction_of_normalizedGradientRicciSoliton hn hdim x m hm
    (fun n => hfloor (x n)) H r R hH hsmall c hf hq
  let z := fun n => x (c.seq n)
  let hp := fun n => hm.trans_le (hfloor (z n))
  have hs (n : ℕ) : h ≤ metricScalarAt g (z n)/2 := by linarith [hfloor (z n)]
  let test := fun n C i => W.retainsScalarCurvatureJets n i C (hp n) h
  obtain ⟨Z,hall,hfactor⟩ := hD test (fun n C hC =>
    W.eventually_retainsScalarCurvatureJets n hC (hp n) hh (hs n))
  have hnorm := L.center_norm_eq_one_of_rank_one hn hdim v hA hpos hrank hf hH c
  have hlim := c.center_norm_tendsto hn x (fun n => hm.trans_le (hfloor (x n))) ⟨by linarith,hH.le⟩
  rw [hnorm] at hlim
  let t : Iio h := ⟨0,hh⟩
  obtain ⟨y⟩ := Z.strictPast_nonempty t
  have hj := Z.further.mono (fun _ hi => hi.2)
  obtain ⟨u,k,hk,hS,hjets⟩ :=
    Z.original_center_jets_of_concentrated_exhaustion hex hR₀ hj y (hall _)
  let G := SliceManifold.metric Z.limit.strictPast 0 4
  have hS' : metricScalarAt G u = 1 := hS
  have hn' : curvDerivNorm 0 G u = 1 := tendsto_nhds_unique (hjets 0) (hlim.comp hk.tendsto_atTop)
  have hseed : ambientRankUpToTwo G u = 1 := by
    change rankUpToTwo (metricScalarAt G u) (curvDerivNorm 0 G u) = 1
    rw [hS', hn']
    norm_num [rankUpToTwo]
  have hbounds := original_regular_curvature_controls_of_closed_canonical_regularity_concentrated
    W hdim hzero κ
    hcompare h17 hmin hexclude hsmooth hm hfloor hH hsmall hh hdepth x hf hq c Z
  have hpast (s : ℝ) (hs₀ : s ≤ 0) (w : SliceManifold Z.limit.strictPast s 4) :=
    Z.every_earlier_slice_rank_one hall hfactor hbounds u hseed hs₀ w
  obtain ⟨η,hη,hvolume⟩ := W.exists_uniform_scalar_ball_noncollapse
  have hin : (Iio h).Nontrivial :=
    ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩
  obtain ⟨hflat,ancient⟩ := Z.normalized_round_factor_and_zero_slice_of_concentrated_exhaustion
    hin hall hbounds hpast hex hη hvolume hCV u hS'
  exact ⟨c.seq,c.seq_strict,h,hh,hs,R₀,hR₀,Z,⟨η / 8^4 / 2,by positivity,fun _ => ancient⟩,
    hflat,u,k,hk,hS',hn',hjets⟩

end RicciFlow.VolumeDichotomy
