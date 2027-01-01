/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Proposition22RankOne
import RicciFlow.VolumeDichotomy.SelectedFixedRoundAncientFactor

/-! # Proposition 2.2 of the volume dichotomy manuscript -/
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

attribute [local instance] SpecificMetricThreeFactor.metricSpace SpecificMetricThreeFactor.charted
  SpecificMetricThreeFactor.smooth SpecificMetricThreeFactor.sigmaCompact
local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

/-- A single fixed smooth three-manifold and cylinder map realize the
normalized ancient line factor of this particular closed diagonal. -/
def SelectedScalarLimit.HasNormalizedRoundAncientFactor
    {W : CandidateCanonicalLimitWitness (N := N) g f hn o} {μ : M → ℝ → Measure M}
    {p : ℕ → M} {hp : ∀ n, 0 < metricScalarAt g (p n)}
    {h : ℝ} {hh : 0 < h} {hs : ∀ n, h ≤ metricScalarAt g (p n) / 2} {R : ℝ}
    {extra : ℕ → Set M → ℕ → Prop}
    (Z : SelectedScalarLimit W μ p hp hh hs R extra) (hin : (Iio h).Nontrivial) (κ : ℝ) : Prop :=
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ hεh : ε < h,
      let a : Iio h := ⟨0, hh⟩
      let A : TopologicalSpace.Opens (SliceManifold Z.limit.strictPast a 4) := ⊤
      let G := SliceManifold.flowBoxMetric ordConnected_Iio hin Z.limit.compatible_charts A
      ∃ D : SpecificMetricThreeFactor (G 0) (Z.split.factor.Slice a),
        let q := fun r => (Diffeomorph.pullbackMetricCross (G r) D.product).sliceFst 0
        RicciFlow.Geometry.IsRicciFlowOn q (Iio ε) ∧
        (∀ r < ε, RiemannianMetricComplete (q r) ∧
          SpatialScalarNoncollapse (q r) κ) ∧
        (∀ (r : ℝ) (hr : r < ε), ∃ Φ : (D.Carrier × ℝ) ≃ₘ⟮
            𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 3).prod 𝓘(ℝ, ℝ), 𝓡 4⟯
            SliceManifold Z.limit.strictPast r 4,
          Diffeomorph.pullbackMetricCross (SliceManifold.metric Z.limit.strictPast r 4) Φ =
            (q r).prod (euclideanMetric (E := ℝ)) ∧
          let t : Iio h := ⟨r,hr.trans hεh⟩
          (∀ (n : D.Carrier) (z : ℝ), Z.split.nativeSliceCoordinate t (Φ (n,z)) = z) ∧
          ∃ e : D.Carrier ≃ Z.split.factor.Slice t,
            (∀ n, e n = ((Z.split.identify t).symm
              (SliceManifold.toSlice t.2 (Φ (n,0)))).ofLp.1) ∧
            ∀ x y, edist (e x) (e y) = riemannianEDistOf (q r) x y) ∧
        ∃ φ : SphereTwo × ℝ → D.Carrier,
          ∃ hφ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ))
              𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 3) ∞ φ,
            Function.Surjective φ ∧ ∀ (t : ℝ) (ht : t ≤ 0),
              localPullMetric (q t) φ hφ =
                (scaleMetric (2 * (1 - t)) (by linarith)
                  (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).prod
                    (euclideanMetric (E := ℝ))

/-- Every limiting sectional matrix is nonnegative. At rank one the full
prescribed sequence has the normalized curvature and projector derivative
limits, and a diagonal from those same centers recovers the normalized complete
ancient three-flow and the local round-flat time-zero metric. -/
theorem proposition_2_2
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
    (hq : Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center) atTop (𝓝 0)) :
    A.PosSemidef ∧ (A.rank = 1 → IntrinsicRankOneDerivativeDecay v ∧
      ∃ (l : ℕ → ℕ), StrictMono l ∧ ∃ h : ℝ, ∃ hh : 0 < h,
      ∃ hs : ∀ n, h ≤ metricScalarAt g (v (l n)).center / 2,
      ∃ R₀ : ℝ, 0 < R₀ ∧
      ∃ Z : SelectedScalarLimit W (fun y t => κ y t) (fun n => (v (l n)).center)
        (fun n => (v (l n)).scalar_pos) hh hs R₀
        (fun n C i => W.retainsScalarCurvatureJets n i C (v (l n)).scalar_pos h),
        (∃ κ' : ℝ, 0 < κ' ∧
          let hin : (Iio h).Nontrivial :=
            ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩
          Z.HasNormalizedRoundAncientFactor hin κ') ∧
        HasRoundSurfaceFlatPlaneRealization (SliceManifold.metric Z.limit.strictPast 0 4) ∧
        ∃ (x : SliceManifold Z.limit.strictPast 0 4) (k : ℕ → ℕ), StrictMono k ∧
          metricScalarAt (SliceManifold.metric Z.limit.strictPast 0 4) x = 1 ∧
          ∀ j : ℕ, Tendsto (fun i => curvDerivNorm j
            (scalarBlowupMetric hn (v (l (k i))).scalar_pos 0) (v (l (k i))).center) atTop
              (𝓝 (curvDerivNorm j (SliceManifold.metric Z.limit.strictPast 0 4) x))) := by
  refine ⟨horizontalSectionalLimits_posSemidef hn hdim hzero κ hcompare hreg hexclude hvol
    (mem_sectionalClusterSet_iff.mpr ⟨v,hf,hq,hA⟩),?_⟩
  intro hrank
  have hdecay := (rank_one_derivatives_of_zero_avr W hdim hzero κ hcompare hreg hexclude hvol
    hLu hmin hline hcodim hsmooth hgeometry hcharts hCMZ hCN hex hCV v hA hrank hf hq).2.2
  obtain ⟨l,hl,h,hh,hs,R,hR,Z,hall,_,hbound,hpast,hflat,_,_,x,k,hk,hS,hjet⟩ :=
    exists_original_round_flat_diagonal_of_zero_avr W hdim hzero κ hcompare hreg hexclude hvol
      hLu hmin hline hcodim hsmooth hgeometry hcharts hCMZ hCN hex hCV v hA hrank hf hq
  obtain ⟨η,hη,hvolume⟩ := hvol
  refine ⟨hdecay,l,hl,h,hh,hs,R,hR,Z,⟨η / 8^4 / 2,by positivity,?_⟩,
    hflat 0 le_rfl,x,k,hk,hS,hjet⟩
  intro hin
  exact Z.exists_fixed_normalized_round_ancient_factor hin hall hbound hpast hex hη hvolume hCV x hS

end RicciFlow.VolumeDichotomy
