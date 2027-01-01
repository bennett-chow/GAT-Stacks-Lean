/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.OriginalRankOneDiagonal
import RicciFlow.VolumeDichotomy.SelectedOrdinaryRankOneFactor

/-! # The fixed complete ordinary ancient three-factor from the original rank-one sequence -/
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

/-- Every prescribed scalar-normalized rank-one limit is recovered by a closed
diagonal with one fixed complete ordinary noncollapsed three-factor on the
entire strict past of the normalization slice, and one original normalized center. -/
theorem exists_original_complete_ordinary_rank_one_factor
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
      NoncollapsedClosedTangentGeometryStatement E N)
    (hcharts : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      ClosedLimitRegularSliceExistenceStatement E N)
    (hCMZ : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      CMZInteriorRescalingStatement (E := E) (N := N))
    (hCN : CarrilloNiFourDimensionalStatement.{u})
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    (hCV : CohnVossenSurfaceStatement.{u})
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
      (∃ κ : ℝ, 0 < κ ∧ ∀ s : Iio (0 : ℝ),
        let hin : (Iio h).Nontrivial :=
          ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩
        Z.split.HasOrdinarySpecifiedPastFactor hin Z.limit.compatible_charts ⟨s,s.2.trans hh⟩
          0 κ) ∧
      ∃ (x : SliceManifold Z.limit.strictPast 0 4) (k : ℕ → ℕ), StrictMono k ∧
        metricScalarAt (SliceManifold.metric Z.limit.strictPast 0 4) x = 1 ∧
        ∀ j : ℕ, Tendsto (fun i => curvDerivNorm j
          (scalarBlowupMetric hn (v (l (k i))).scalar_pos 0) (v (l (k i))).center) atTop
            (𝓝 (curvDerivNorm j (SliceManifold.metric Z.limit.strictPast 0 4) x)) := by
  obtain ⟨l,hl,h,hh,hs,R,hR,Z,hall,hfactor,hbounds,hpast,x,k,hk,hS,hjets⟩ :=
    exists_original_rank_one_diagonal_of_zero_avr W hdim hzero κ hcompare hreg hexclude
      hvol hLu hmin hline hcodim hsmooth hgeometry hcharts hCMZ hCN hex v hA hrank hf hq
  obtain ⟨η,hη,hvolume⟩ := hvol
  refine ⟨l,hl,h,hh,hs,R,hR,Z,hall,hfactor,hbounds,hpast,?_,x,k,hk,hS,hjets⟩
  refine ⟨η / 8^4 / 2,by positivity,?_⟩
  intro s hin
  exact Z.ordinary_specified_factor_on_negative_times hin hall hbounds hpast hex hη hvolume hCV s

end RicciFlow.VolumeDichotomy
