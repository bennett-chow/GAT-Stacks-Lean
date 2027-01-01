/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConcentratedSelectedFutureContinuousRegularity
import RicciFlow.VolumeDichotomy.ConcentratedClosedCanonicalPoleCoverRegularFactor
import RicciFlow.VolumeDichotomy.ClosedCanonicalSectionalCompactness
import RicciFlow.VolumeDichotomy.SplitSmoothFactorGeometry
import RicciFlow.VolumeDichotomy.ConcentratedRegularSliceComparison

/-! # All interior times of the original ancient scalar-normalized diagonal -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.SmoothFlow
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

/-- For each escaping sequence from the original zero-AVR model, the
single selected ancient metric flow is regular at every strictly earlier
point and every slice has a complete smooth three-dimensional factor. -/
theorem exists_all_times_regular_diagonal_of_pole_covers_concentrated
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hLu : PengLuConjugateKernelCompactness E M N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hline : ClosedFourDimensionalStrongLimitLine E N)
    (hcovers : ClosedTerminalPoleSingularCoverStatement E N)
    (hsmooth : ClosedConcentratedRegularSliceComparison E N)
    (hgeometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedTangentGeometryStatement E N)
    (hCMZ : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      CMZInteriorRescalingStatement (E := E) (N := N))
    (hCN : CarrilloNiFourDimensionalStatement.{u})
    (x : ℕ → M) (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0)) :
    ∃ m : ℝ, ∃ hm : 0 < m, ∃ hfloor : ∀ y, m ≤ metricScalarAt g y,
    ∃ H r R : ℝ, ∃ hH : 0 < H, ∃ hscale : H < m / 4, 0 < r ∧ 0 < R ∧
    ∃ (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor (x n))))
      x (-H) H (by linarith) r R),
      ∃ h : ℝ, ∃ hh : 0 < h, ∃ hdepth : h < H / 2, ∃ R₀ : ℝ, 0 < R₀ ∧
        let z := fun n => x (c.seq n)
        let hs : ∀ n, h ≤ metricScalarAt g (z n) / 2 := fun n => by linarith [hfloor (z n)]
        ∀ extra : ℕ → Set M → ℕ → Prop, (∀ n C, IsCompact C → ∀ᶠ i in atTop, extra n C i) →
          ∃ Z : SelectedScalarLimit W (fun y t => κ y t) z
            (fun n => hm.trans_le (hfloor (z n))) hh hs R₀ extra,
            ∃ hall : ∀ (t : Iio h) (y : Z.limit.strictPast.Slice t),
              Z.limit.strictPast.HasLocalDimension ⟨t, y⟩ 4,
              Z.split.SmoothFactorGeometry hall Z.intrinsic := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  obtain ⟨m,hm,hfloor,H,r,R,hH,hsmall,hr,hR,⟨c⟩⟩ :=
    W.exists_twoSided_scalar_chart_of_closed_regularity hdim hzero κ hcompare h17 hmin
      hexclude W.exists_uniform_scalar_ball_noncollapse x hf hq
  obtain ⟨h,hh,hdepth,R₀,hR₀,hD⟩ :=
    W.regular_factor_diagonal_of_chart_of_pole_covers_concentrated hdim κ hcompare
    hLu hmin hline hcovers
      hm hfloor hH hsmall c hf hq hzero h17 hexclude hsmooth
  refine ⟨m,hm,hfloor,H,r,R,hH,hsmall,hr,hR,c,h,hh,hdepth,R₀,hR₀,?_⟩
  intro z hs extra he
  obtain ⟨Z⟩ := exists_selectedScalarLimit hD he
  have hd := Z.all_times_four_regular_of_future_continuous_concentrated hdim
    hsmooth hgeometry
    (futureContinuousClosedLimitRegularSliceExistence_of_pole_covers hcovers) hCMZ hCN
  exact ⟨Z,hd,Z.split.smoothFactorGeometry_of_ambient_cone hd Z.intrinsic Z.cone⟩

end RicciFlow.VolumeDichotomy
