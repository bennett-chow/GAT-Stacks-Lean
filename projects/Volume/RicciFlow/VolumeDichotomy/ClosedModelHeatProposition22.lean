/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedModelScalarBallProposition22
import RicciFlow.VolumeDichotomy.ClosedModelRegularityFromSplitStatic
import RicciFlow.VolumeDichotomy.ClosedModelPositiveSource
import RicciFlow.VolumeDichotomy.EuclideanIshiiProof

/-! # One constructed kernel for all applications of Proposition 2.2

The model and the closed-flow split/static theorem supply every heat input.
The zero-AVR point, frames and limiting matrix are chosen afterwards. -/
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

/-- Choose the model kernel before the zero-AVR point or frames. The same family
occurs in the comparison, uniform regularity, and selected limit in the conclusion. -/
theorem CandidateCanonicalLimitWitness.exists_kernel_for_proposition_2_2_of_split_static
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (h17 : BamlerUnitSplitStaticStatement E N) :
    ∃ κ : M → Kernel ℝ M, (∀ p, IsMarkovKernel (κ p)) ∧
      HasMinimalRescaledPoleKernels hn (fun p t => κ p t) ∧
      ∀ (_hdim : Module.finrank ℝ E = 4) (p : M) (_hzero : BallVolumeRatioLimit g p 0)
        (_hexclude : ZeroAVRCylinderExclusionStatement hn)
        (_hline : ClosedFourDimensionalStrongLimitLine E N)
        (_hcodim : ClosedFourDimensionalSingularDimension E N)
        (_hsmooth : ClosedFourDimensionalRegularSliceComparison E N)
        (_hgeometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
          FutureContinuousClosedTangentGeometryStatement E N)
        (_hcharts : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
          FutureContinuousClosedLimitRegularSliceExistenceStatement E N)
        (_hCMZ : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
          CMZInteriorRescalingStatement (E := E) (N := N))
        (_hCN : CarrilloNiFourDimensionalStatement.{u})
        (_hex : ClosedFourDimensionalRegularSliceExhaustion E N)
        (_hCV : CohnVossenSurfaceStatement.{u})
        (v : ℕ → ScalarSectionalFrame g f) (A : Matrix (Fin 3) (Fin 3) ℝ),
        Tendsto (fun n => (v n).matrix) atTop (𝓝 A) →
        Tendsto (fun n => f (v n).center) atTop atTop →
        Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center) atTop (𝓝 0) →
        A.PosSemidef ∧ (A.rank = 1 → IntrinsicRankOneDerivativeDecay v ∧
          ∃ (l : ℕ → ℕ), StrictMono l ∧ ∃ h : ℝ, ∃ hh : 0 < h,
          ∃ hs : ∀ n, h ≤ metricScalarAt g (v (l n)).center / 2,
          ∃ R₀ : ℝ, 0 < R₀ ∧
          ∃ Z : SelectedScalarLimit W (fun y t => κ y t) (fun n => (v (l n)).center)
            (fun n => (v (l n)).scalar_pos) hh hs R₀
            (fun n C i => W.retainsScalarCurvatureJets n i C (v (l n)).scalar_pos h),
            (∃ κ' : ℝ, 0 < κ' ∧
              let hin : (Iio h).Nontrivial :=
                ⟨h - 1,by change h - 1<h; linarith,h - 2,by change h - 2<h; linarith,by linarith⟩
              Z.HasNormalizedRoundAncientFactor hin κ') ∧
            HasRoundSurfaceFlatPlaneRealization (SliceManifold.metric Z.limit.strictPast 0 4) ∧
            ∃ (x : SliceManifold Z.limit.strictPast 0 4) (k : ℕ → ℕ), StrictMono k ∧
              metricScalarAt (SliceManifold.metric Z.limit.strictPast 0 4) x = 1 ∧
              ∀ j : ℕ, Tendsto (fun i => curvDerivNorm j
                (scalarBlowupMetric hn (v (l (k i))).scalar_pos 0) (v (l (k i))).center) atTop
                  (𝓝 (curvDerivNorm j (SliceManifold.metric Z.limit.strictPast 0 4) x))) := by
  obtain ⟨κ, hprob, hmin, _, hcompare, _⟩ :=
    W.exists_minimal_kernel_with_positive_source (euclideanIshiiSupersolution (E := E))
  let : ∀ p, IsMarkovKernel (κ p) := hprob
  have hreg := W.uniform_regularity_of_closed_split_static κ hmin h17
  refine ⟨κ, hprob, hmin, ?_⟩
  intro hdim p hzero hexclude hline hcodim hsmooth hgeometry hcharts hCMZ hCN hex hCV v A hA hf hq
  exact proposition_2_2_of_closed_model W hdim hzero κ hcompare hreg hexclude
    (pengLu_conjugate_kernel_compactness E M N) hmin hline hcodim hsmooth hgeometry hcharts hCMZ
    hCN hex hCV v hA hf hq

end RicciFlow.VolumeDichotomy
