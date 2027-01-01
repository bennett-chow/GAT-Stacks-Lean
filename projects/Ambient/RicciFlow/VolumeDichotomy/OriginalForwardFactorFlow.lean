/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.FutureContinuousAllTimeRegularFactor
import RicciFlow.VolumeDichotomy.SelectedForwardScalar
import RicciFlow.VolumeDichotomy.CanonicalForwardFactorNative

/-! # Forward native three-factor flows from the raw original subcritical sequence

No rank-one hypothesis, scalar slice bound, or Cohn--Vossen input is used.
The factor is complete initially; its later image need not exhaust the later
slice until a separate scalar-bound/surjectivity argument applies.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.CheegerGromovCompactness
namespace RicciFlow.VolumeDichotomy
universe u
/-- The actual specified complete factor at each reference slice carries a
fixed genuine native Ricci-flow product on every closed forward window. The
ambient product map is explicit; later completeness/onto claims are absent. -/
def InteriorGaussianSplit.FullNativeForwardFactorFlows
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)
    (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart) : Prop :=
  ∀ (a d : ℝ) (had : a < d) (hd : d < h) (_y₀ : L.factor.Slice ⟨a, lt_trans had hd⟩),
    let g := SliceManifold.flowBoxMetric ordConnected_Iio hin hc
      (⊤ : TopologicalSpace.Opens (SliceManifold F a 4))
    ∃ D : SpecificMetricThreeFactor (g a) (L.factor.Slice ⟨a, lt_trans had hd⟩),
      let _ : MetricSpace D.Carrier := D.metricSpace
      let _ := D.charted
      let _ := D.smooth
      let _ := D.sigmaCompact
      let q := fun r => (Diffeomorph.pullbackMetricCross (g r) D.product).sliceFst 0
      (∀ r ∈ Icc a d, Diffeomorph.pullbackMetricCross (g r) D.product =
        (q r).prod (euclideanMetric (E := ℝ))) ∧
      IsSolutionOn (nativeWorldlineClosedSolution q a d had.le) ∧
      RicciFlow.Geometry.IsRicciFlowOn q (Icc a d)

/-- All actual regular intrinsic native slices and the ambient cone produce
these forward factors; a factor flow is not an input. -/
theorem InteriorGaussianSplit.fullNativeForwardFactorFlows_of_regular_geometry
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)
    (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hall : ∀ t : Iio h, ∀ y : F.Slice t, F.HasLocalDimension ⟨t, y⟩ 4)
    (hint : F.IsIntrinsic) (hne : ∀ t : Iio h, Nonempty (F.Slice t))
    (hcone : AmbientRegularCurvatureCone F) : L.FullNativeForwardFactorFlows hin hc := by
  intro a d had hd y₀
  exact L.exists_canonical_full_forward_factor_native hin hc hall hint hne hcone a d had hd y₀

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

/-- From the same raw original zero-AVR witness and escaping subcritical
sequence as the all-times regular diagonal theorem, one actual selected Z has
complete specified spatial factors and genuine fixed native forward factor
flows on every [a,d] with a<d<h. No rank or Cohn--Vossen premise is added. -/
theorem exists_original_forward_factor_flows_of_zero_avr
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
    (x : ℕ → M) (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0)) :
    ∃ m : ℝ, ∃ hm : 0 < m, ∃ hfloor : ∀ y, m ≤ metricScalarAt g y,
    ∃ H r R : ℝ, ∃ hH : 0 < H, ∃ hscale : H < m / 4, 0 < r ∧ 0 < R ∧
    ∃ (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor (x n))))
      x (-H) H (by linarith) r R) (L : CenteredPotentialLine hn c),
      HasNonnegativeThreeFactorPatch hn c L ∧
      ∃ h : ℝ, ∃ hh : 0 < h, ∃ hdepth : h < H / 2, ∃ R₀ : ℝ, 0 < R₀ ∧
        let z := fun n => x (c.seq n)
        let hs : ∀ n, h ≤ metricScalarAt g (z n) / 2 := fun n => by linarith [hfloor (z n)]
        ∀ extra : ℕ → Set M → ℕ → Prop, (∀ n C, IsCompact C → ∀ᶠ i in atTop, extra n C i) →
          ∃ Z : SelectedScalarLimit W (fun y t => κ y t) z
            (fun n => hm.trans_le (hfloor (z n))) hh hs R₀ extra,
            ∃ hall : ∀ (t : Iio h) (y : Z.limit.strictPast.Slice t),
              Z.limit.strictPast.HasLocalDimension ⟨t, y⟩ 4,
              Z.split.SmoothFactorGeometry hall Z.intrinsic ∧
                let hin : (Iio h).Nontrivial :=
                  ⟨h - 1, by change h - 1 < h; linarith,
                    h - 2, by change h - 2 < h; linarith, by linarith⟩
                Z.split.FullNativeForwardFactorFlows hin Z.limit.compatible_charts := by
  obtain ⟨m, hm, hfloor, H, r, R, hH, hscale, hr, hR, c, L, hpatch,
      h, hh, hdepth, R₀, hR₀, hD⟩ :=
    exists_all_times_regular_diagonal_of_future_continuous_zero_avr W hdim hzero κ hcompare
      hreg hexclude hvol
      hLu hmin hline hcodim hsmooth hgeometry hcharts hCMZ hCN x hf hq
  refine ⟨m, hm, hfloor, H, r, R, hH, hscale, hr, hR, c, L, hpatch,
    h, hh, hdepth, R₀, hR₀, ?_⟩
  intro z hs extra he
  obtain ⟨Z, hall, hgeom⟩ := hD extra he
  refine ⟨Z, hall, hgeom, ?_⟩
  intro hin
  exact Z.split.fullNativeForwardFactorFlows_of_regular_geometry hin Z.limit.compatible_charts
    hall Z.intrinsic Z.strictPast_nonempty Z.cone
end RicciFlow.VolumeDichotomy
