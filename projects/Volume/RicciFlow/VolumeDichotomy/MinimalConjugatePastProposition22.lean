/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MinimalConjugatePastSelection
import RicciFlow.VolumeDichotomy.MinimalConjugatePastComparison
import RicciFlow.VolumeDichotomy.MinimalConjugatePastExtensionRegularity
import RicciFlow.VolumeDichotomy.MinimalConjugateCutoffMassOriginal
import RicciFlow.VolumeDichotomy.PengLuProposition22

/-! # Proposition 2.2 for the original minimal kernel with proved past normalization -/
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

/-- Apply Proposition 2.2 to the proved Markov past-Dirac extension, then
return the same selected physical rows and the same limit geometry for the
original kernel. No probability or Markov premise is imposed on that kernel. -/
theorem proposition_2_2_of_minimal_past_kernel
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M)
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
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
            ⟨h - 1,by change h - 1<h; linarith,h - 2,by change h - 2<h; linarith,by linarith⟩
          Z.HasNormalizedRoundAncientFactor hin κ') ∧
        HasRoundSurfaceFlatPlaneRealization (SliceManifold.metric Z.limit.strictPast 0 4) ∧
        ∃ (x : SliceManifold Z.limit.strictPast 0 4) (k : ℕ → ℕ), StrictMono k ∧
          metricScalarAt (SliceManifold.metric Z.limit.strictPast 0 4) x = 1 ∧
          ∀ j : ℕ, Tendsto (fun i => curvDerivNorm j
            (scalarBlowupMetric hn (v (l (k i))).scalar_pos 0) (v (l (k i))).center) atTop
              (𝓝 (curvDerivNorm j (SliceManifold.metric Z.limit.strictPast 0 4) x))) := by
  let κ' := fun x => pastDiracKernel (κ x) x
  let : ∀ x, IsMarkovKernel (κ' x) := fun x => W.minimal_pastDiracKernel_isMarkov κ hmin x
  have heq : ∀ x t, t < 0 → κ x t = κ' x t :=
    fun x t ht => (pastDiracKernel_apply_of_neg (κ x) x ht).symm
  have hcompare' := hcompare.congr_past heq
  obtain ⟨ε,hε,hε1,hregular⟩ := hreg
  have hreg' : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      LiWangRegularityStatement hn (fun x t => κ' x t) ε :=
    ⟨ε,hε,hε1,hregular.congr_past heq⟩
  have hmin' := hmin.pastDiracKernel κ
  obtain ⟨hpositive,hrest⟩ := proposition_2_2_of_closed_model_and_minimal_kernel W hdim hzero
    κ' hcompare' hreg' hexclude hmin' hline hcodim hsmooth hgeometry hcharts hCMZ hCN hex hCV
    v hA hf hq
  refine ⟨hpositive,?_⟩
  intro hrank
  obtain ⟨hdecay,l,hl,h,hh,hs,R₀,hR,Z,hgeometryZ⟩ := hrest hrank
  let Zold := Z.congr_past (fun x t ht => (heq x t ht).symm)
  exact ⟨hdecay,l,hl,h,hh,hs,R₀,hR,Zold,hgeometryZ⟩

end RicciFlow.VolumeDichotomy
