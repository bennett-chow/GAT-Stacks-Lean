/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCanonicalRankOneCapture
import RicciFlow.VolumeDichotomy.MinimalConjugatePastComparison

/-! # Proposition 2.2 from the canonical coordinate on the actual closed model -/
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

/-- Proposition 2.2 for the original time-measurable minimal kernel. Only the
canonical coordinate is needed to construct the scalar charts, recover the
complete ancient factor, and pass all derivatives along the prescribed sequence.
The closed-flow regularity input and the independent limit geometry are explicit. -/
theorem proposition_2_2_of_closed_canonical_coordinate
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M)
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (h17 : BamlerUnitSplitStaticStatement E N)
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
  let κ' := fun y => pastDiracKernel (κ y) y
  let : ∀ y, IsMarkovKernel (κ' y) := fun y => W.minimal_pastDiracKernel_isMarkov κ hmin y
  have hmin' := hmin.pastDiracKernel κ
  have hcompare' := hcompare.pastDirac κ
  have heq (y : M) (t : ℝ) (ht : t < 0) : κ' y t = κ y t :=
    pastDiracKernel_apply_of_neg (κ y) y ht
  have hpos := W.horizontalSectionalLimits_posSemidef_of_closed_regularity hdim hzero κ
    hcompare h17 hmin hexclude (mem_sectionalClusterSet_iff.mpr ⟨v,hf,hq,hA⟩)
  refine ⟨hpos,?_⟩
  intro hrank
  have hcapture (w : ℕ → ScalarSectionalFrame g f)
      (hw : Tendsto (fun n => (w n).matrix) atTop (𝓝 A))
      (hwf : Tendsto (fun n => f (w n).center) atTop atTop)
      (hwq : Tendsto (fun n => metricScalarAt g (w n).center / f (w n).center) atTop (𝓝 0)) :
      HasNormalizedRoundScalarDiagonal W (fun y t => κ y t) w :=
    (exists_normalized_round_scalar_diagonal_of_canonical_coordinate W hdim hzero κ'
      hcompare' h17 hexclude hmin' hline hcodim hsmooth hgeometry hcharts hCMZ hCN hex hCV
      w hw hwf hwq hpos hrank).congr_past heq
  obtain ⟨m,_,_,_,hm,_,_,_,hfloor,_⟩ :=
    W.scalar_scale_cylinders_of_closed_regularity hdim hzero κ' hcompare' h17 hmin' hexclude
  have hdecay := rank_one_derivative_decay_of_subsequential_jets g f hn v hm
    (fun n => hfloor (v n).center) hdim hq hpos hrank hA (fun σ hσ =>
      (hcapture (fun i => v (σ i)) (hA.comp hσ.tendsto_atTop)
        (hf.comp hσ.tendsto_atTop) (hq.comp hσ.tendsto_atTop)).exists_subsequence_normalized_jets)
  obtain ⟨l,hl,h,hh,hs,R,hR,Z,⟨η,hη,hfactor⟩,hflat,x,k,hk,hS,_,hjet⟩ :=
    hcapture v hA hf hq
  refine ⟨hdecay,l,hl,h,hh,hs,R,hR,Z,⟨η,hη,?_⟩,hflat,x,k,hk,hS,hjet⟩
  exact hfactor _

end RicciFlow.VolumeDichotomy
