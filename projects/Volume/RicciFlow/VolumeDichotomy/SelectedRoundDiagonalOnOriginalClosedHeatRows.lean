/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedInteriorRegularityOnOriginalClosedHeatRows
import RicciFlow.VolumeDichotomy.ClassicalDichotomyRetainedTangentMetrics
import RicciFlow.VolumeDichotomy.SelectedConcentratedOriginalCenterJets
import RicciFlow.VolumeDichotomy.SelectedConcentratedNormalizedRoundFactor
import RicciFlow.VolumeDichotomy.ClosedCanonicalRoundCapture
import RicciFlow.VolumeDichotomy.ConcentratedClosedCanonicalPoleCoverAllTimes
import RicciFlow.VolumeDichotomy.ConcentratedClosedCanonicalSelectedJets
import RicciFlow.VolumeDichotomy.PengLuCompactnessTheorem
import RicciFlow.VolumeDichotomy.ConcentratedRegularSliceComparison

/-! # Round scalar diagonals from heat and volume on the original closed rows -/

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

/-- The original closed chart and kernel tests give local dimension four at every
point of every strictly earlier slice of this scalar limit. -/
theorem SelectedScalarLimit.all_times_four_regular_from_original_closed_heat_rows
    {W : CandidateCanonicalLimitWitness (N := N) g f hn o} {μ : M → ℝ → Measure M}
    {p : ℕ → M} {hp : ∀ n, 0 < metricScalarAt g (p n)} {h : ℝ} {hh : 0 < h}
    {hs : ∀ n, h ≤ metricScalarAt g (p n) / 2} {R : ℝ} {extra : ℕ → Set M → ℕ → Prop}
    (Z : SelectedScalarLimit W μ p hp hh hs R extra) [CompactSpace N]
    [NeZero (Module.finrank ℝ E)] (hdim : Module.finrank ℝ E = 4)
    (radius : BamlerCurvatureRadiusStatement E N)
    (trajectories : ClosedSelfsimilarTrajectoryRegularityStatement E N) :
    ∀ (t : Iio h) (y : Z.limit.strictPast.Slice t),
      Z.limit.strictPast.HasLocalDimension ⟨t,y⟩ 4 := by
  have h17 : BamlerUnitSplitStaticStatement E N := radius.toUnitSplitStatic
  let hthree := radius.toClosedPastThreeSplitUnitRegularity
  have ages := closedRegularChartEntropyReference_of_closed_radii E N h17 hthree
  have smooth := closedConcentratedRegularSliceComparison_of_regular_pole_ages h17 hthree ages
  have conc : Z.limit.limit.flow.IsHConcentrated (bamlerHn 4) := by
    simpa only [hdim] using (Z.limit.bounds _ Subset.rfl).concentrated
  intro t y
  apply Z.presentation.regular_has_dimension_four_concentrated hdim smooth hh.le
    Z.limit.allTimes Z.limit.futureContinuous Z.limit.pole conc
  apply closedLimitStrictPast_regular_of_all_interior_poles _ Z.limit.allTimes _ t y
  intro b hb z
  exact Z.interior_pole_regular_from_original_closed_heat_centers hdim radius trajectories hb z

set_option maxHeartbeats 1200000 in
-- The kernel must identify the original scalar jets on both selected subsequences.
/-- The closed heat tests give a complete regular scalar limit at every time and recover
the normalized round diagonal with all curvature derivatives at the original centers. -/
theorem normalized_round_diagonal_from_original_closed_heat_rows
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (radius : BamlerCurvatureRadiusStatement E N)
    (trajectories : ClosedSelfsimilarTrajectoryRegularityStatement E N)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hline : ClosedFourDimensionalStrongLimitLine E N)
    (hcovers : ClosedTerminalPoleSingularCoverStatement E N)
    (hsmooth : ClosedConcentratedRegularSliceComparison E N)
    (hex : ClosedConcentratedRegularSliceExhaustion E N)
    (hCV : CohnVossenSurfaceStatement.{u})
    (v : ℕ → ScalarSectionalFrame g f) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Tendsto (fun n => (v n).matrix) atTop (𝓝 A))
    (hf : Tendsto (fun n => f (v n).center) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center) atTop (𝓝 0))
    (hpos : A.PosSemidef) (hrank : A.rank = 1) :
    HasNormalizedRoundScalarDiagonal W (fun y t => κ y t) v := by
  have h17 : BamlerUnitSplitStaticStatement E N := radius.toUnitSplitStatic
  let : CompactSpace N := ⟨W.source.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  let x := fun n => (v n).center
  obtain ⟨m,hm,hfloor,H,r,R,hH,hsmall,_hr,_hR,⟨c⟩⟩ :=
    W.exists_twoSided_scalar_chart_of_closed_regularity hdim hzero κ hcompare h17 hmin
      hexclude W.exists_uniform_scalar_ball_noncollapse x hf hq
  obtain ⟨h,hh,hdepth,R₀,hR₀,hD⟩ :=
    W.regular_factor_diagonal_of_chart_of_pole_covers_concentrated hdim κ hcompare
      (pengLu_conjugate_kernel_compactness E M N) hmin hline hcovers hm hfloor hH hsmall
      c hf hq hzero h17 hexclude hsmooth
  obtain ⟨L⟩ := centeredPotentialLineExtraction_of_normalizedGradientRicciSoliton hn hdim x m hm
    (fun n => hfloor (x n)) H r R hH hsmall c hf hq
  let z := fun n => x (c.seq n)
  let hp := fun n => hm.trans_le (hfloor (z n))
  have hs (n : ℕ) : h ≤ metricScalarAt g (z n)/2 := by linarith [hfloor (z n)]
  let test := fun n C i => W.retainsScalarCurvatureJets n i C (hp n) h
  obtain ⟨Z⟩ := exists_selectedScalarLimit (extra := test) hD (fun n C hC =>
    W.eventually_retainsScalarCurvatureJets n hC (hp n) hh (hs n))
  have hall := Z.all_times_four_regular_from_original_closed_heat_rows hdim radius trajectories
  have hfactor := Z.split.smoothFactorGeometry_of_ambient_cone hall Z.intrinsic Z.cone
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
