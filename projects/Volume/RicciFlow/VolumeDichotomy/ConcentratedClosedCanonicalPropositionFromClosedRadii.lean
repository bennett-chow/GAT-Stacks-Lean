/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConcentratedClosedCanonicalRankOneFromClosedRadii
import RicciFlow.VolumeDichotomy.MinimalConjugatePastComparison
import RicciFlow.VolumeDichotomy.ConcentratedRegularSliceComparison

/-! # Proposition 2.2 on the selected concentrated limit of the original closed flow -/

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

/-- In the zero-AVR case, every prescribed escaping frame sequence has
nonnegative limiting horizontal curvature. In the rank-one case its entire
sequence satisfies derivative decay and a subsequence realizes the complete
normalized round ancient factor. The two closed-flow radius results supply the
singular cover and regular-chart existence on the selected limit. -/
theorem proposition_2_2_of_closed_flow_radius_theorems_concentrated
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M)
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hline : ClosedFourDimensionalStrongLimitLine E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (hsmooth : ClosedConcentratedRegularSliceComparison E N)
    (hgeometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedTangentGeometryStatement E N)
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
      HasNormalizedRoundScalarDiagonal W (fun y t => κ y t) v) := by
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
    (exists_normalized_round_scalar_diagonal_of_closed_flow_radius_theorems_concentrated W hdim
    hzero κ'
      hcompare' h17 hexclude hmin' hline hthree hsmooth hgeometry hCMZ hCN hex hCV
      w hw hwf hwq hpos hrank).congr_past heq
  obtain ⟨m,_,_,_,hm,_,_,_,hfloor,_⟩ :=
    W.scalar_scale_cylinders_of_closed_regularity hdim hzero κ' hcompare' h17 hmin' hexclude
  have hdecay := rank_one_derivative_decay_of_subsequential_jets g f hn v hm
    (fun n => hfloor (v n).center) hdim hq hpos hrank hA (fun σ hσ =>
      (hcapture (fun i => v (σ i)) (hA.comp hσ.tendsto_atTop)
        (hf.comp hσ.tendsto_atTop) (hq.comp hσ.tendsto_atTop)).exists_subsequence_normalized_jets)
  exact ⟨hdecay,hcapture v hA hf hq⟩

/-- In the zero-AVR case, every prescribed escaping frame sequence has
nonnegative limiting horizontal curvature. In the rank-one case its entire
sequence satisfies derivative decay and a subsequence realizes the complete
normalized round ancient factor. The two closed-flow radius results supply the
singular cover and regular-chart existence on the selected limit. -/
theorem proposition_2_2_of_closed_flow_radii_and_regular_chart_entropy
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M)
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hline : ClosedFourDimensionalStrongLimitLine E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (ages : ClosedRegularChartEntropyReference E N)
    (hgeometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedTangentGeometryStatement E N)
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
      HasNormalizedRoundScalarDiagonal W (fun y t => κ y t) v) := by
  exact proposition_2_2_of_closed_flow_radius_theorems_concentrated W hdim hzero κ
    hcompare h17 hexclude hmin hline hthree
    (closedConcentratedRegularSliceComparison_of_regular_pole_ages h17 hthree ages)
    hgeometry hCMZ hCN hex hCV v hA hf hq

end RicciFlow.VolumeDichotomy
