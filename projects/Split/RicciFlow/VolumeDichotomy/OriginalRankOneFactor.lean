/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.OriginalRankOneDiagonal
import RicciFlow.VolumeDichotomy.SpecifiedSliceRankOne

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

attribute [local instance] SpecificMetricThreeFactor.metricSpace SpecificMetricThreeFactor.charted
  SpecificMetricThreeFactor.smooth SpecificMetricThreeFactor.sigmaCompact

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- A prescribed rank-one matrix limit is realized at a point of the complete
three-dimensional factor of the original ancient space. Its scalar-normalized
curvature jets come from the same sequence of shrinker points at all orders. -/
theorem exists_original_rank_one_factor_of_zero_avr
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
    (v : ℕ → ScalarSectionalFrame g f) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Tendsto (fun n => (v n).matrix) atTop (𝓝 A)) (hrank : A.rank = 1)
    (hf : Tendsto (fun n => f (v n).center) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center) atTop (𝓝 0)) :
    ∃ h : ℝ, ∃ hh : 0 < h, ∃ F : MetricFlow.{u} (Iio h), ∃ L : InteriorGaussianSplit F,
    ∃ hint : F.IsIntrinsic, ∃ hreg : ∀ (t : Iio h) (y : F.Slice t), F.HasLocalDimension ⟨t, y⟩ 4,
      L.SmoothFactorGeometry hreg hint ∧ HasRegularCurvatureEstimates F ∧
      (∀ t ≤ (0 : ℝ), ∀ x : SliceManifold F t 4,
        ambientRankUpToTwo (SliceManifold.metric F t 4) x = 1 ∧
          0 < metricScalarAt (SliceManifold.metric F t 4) x) ∧
      ∃ y : L.factor.Slice ⟨0,hh⟩,
        let B := splitRegularSliceRealization L ⟨0,hh⟩ y (hreg _) (hint _)
        ∃ (D : SpecificMetricThreeFactor B.model.metric (L.factor.Slice ⟨0,hh⟩))
          (q : D.Carrier × ℝ) (σ : ℕ → ℕ), StrictMono σ ∧
          nativeMetricCurvatureRank D.metric q.1 = 1 ∧
          metricScalarAt B.model.metric (D.product q) = 1 ∧
          (∀ j : ℕ, Tendsto (fun i => curvDerivNorm j
            (scalarBlowupMetric hn (v (σ i)).scalar_pos 0) (v (σ i)).center) atTop
              (𝓝 (curvDerivNorm j B.model.metric (D.product q)))) ∧
          ∀ n r, L.lineCoordinate ⟨0,hh⟩ (B.identify (D.product (n,r))) = r := by
  obtain ⟨l,hl,h,hh,hs,R,hR,Z,hall,hfactor,hbounds,hpast,x,k,hk,hS,hjets⟩ :=
    exists_original_rank_one_diagonal_of_zero_avr W hdim hzero κ hcompare hreg hexclude
      hvol hLu hmin hline hcodim hsmooth hgeometry hcharts hCMZ hCN hex v hA hrank hf hq
  let t : Iio h := ⟨0,hh⟩
  obtain ⟨w⟩ := Z.strictPast_nonempty t
  let y := ((Z.split.identify t).symm w).ofLp.1
  let B := splitRegularSliceRealization Z.split t y (hall _) (Z.intrinsic _)
  obtain ⟨D,_,hcoord⟩ := Z.split.specificFactor_on_regular_slice t y (hall _)
    (Z.intrinsic _) Z.cone
  let q := D.product.symm x
  have hx : D.product q = x := D.product.apply_symm_apply x
  have h₁ := (specified_slice_factor_rank_one Z.split t y (hall _) (Z.intrinsic _) Z.cone
    (hpast 0 le_rfl) D q.1).1
  refine ⟨h,hh,Z.limit.strictPast,Z.split,Z.intrinsic,hall,hfactor,hbounds,hpast,y,D,q,l ∘ k,
    hl.comp hk,h₁,?_,?_,hcoord⟩
  · rw [hx]
    exact hS
  · intro j
    rw [hx]
    exact hjets j

end RicciFlow.VolumeDichotomy
