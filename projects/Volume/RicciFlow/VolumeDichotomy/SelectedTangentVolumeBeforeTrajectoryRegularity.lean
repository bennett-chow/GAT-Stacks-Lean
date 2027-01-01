/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedTangentSourceVolumeAtAllRadii
import RicciFlow.VolumeDichotomy.SelectedPresentation
import RicciFlow.VolumeDichotomy.SelectedSlicesOnPresentedCorrespondence
import RicciFlow.VolumeDichotomy.ClosedSelectedTangentNativeEntropy
import RicciFlow.VolumeDichotomy.ClosedOriginalRadiusSingularDimension
import RicciFlow.VolumeDichotomy.ClosedPoleCoversRegularTimes
import RicciFlow.VolumeDichotomy.FullBamlerThreeSplitUnitRadius

/-! # Native entropy and source volumes on the actual retained tangent -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Bamler.Structure
open Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal NNReal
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

variable {W : CandidateCanonicalLimitWitness (N := N) g f hn o} {μ : M → ℝ → Measure M}
  {p : ℕ → M} {hp : ∀ n, 0 < metricScalarAt g (p n)}
  {h : ℝ} {hh : 0 < h} {hs : ∀ n, h ≤ metricScalarAt g (p n) / 2} {R : ℝ}
  {extra : ℕ → Set M → ℕ → Prop}

namespace SelectedScalarLimit
variable (Z : SelectedScalarLimit W μ p hp hh hs R extra)

/-- Choose the interior tangent on a diagonal of the given classical closed rows. This
retains the actual rescaled metrics, source poles and zero-age Nash anchor. In the outer
correspondence of that very presentation one retained slice supplies representatives
with positive heat mass and a fourth-power volume bound for each target point. -/
theorem exists_presented_tangent_with_native_entropy_and_source_volume
    [CompactSpace N] [NeZero (Module.finrank ℝ E)] (dim : Module.finrank ℝ E = 4)
    (radius : BamlerCurvatureRadiusStatement E N) {b : ℝ} (hb : b < h)
    (z : (closedLimitInteriorPast Z.limit.limit Z.limit.allTimes hb).Slice ⟨0, by simp⟩) :
    ∃ (s : ℕ → ℕ) (hs : StrictMono s)
      (hmem : ∀ i, b ∈ (closedPoleSlab (Z.presentation.depth (s i)) h hh.le).carrier),
    let R := Z.presentation.subsequence s hs.tendsto_atTop
    let B := closedInteriorBasedPole Z.limit.limit Z.limit.allTimes hb z
    let times : ∀ o, (B : ℝ) ∈ (R.poleRows o).times := fun o => match o with
      | none => B.property
      | some i => by
          change (B : ℝ) ∈ (closedPoleSlab (Z.presentation.depth (s i)) h hh.le).carrier
          simpa only [B, closedInteriorBasedPole, closedLimitInteriorPole, add_zero] using hmem i
    ∃ xs : ∀ o, (R.poleRows o).flow.Slice ⟨B, times o⟩, xs none = z ∧
      R.comparison.PointConvergesWithinIn (fun o => ⟨B, times o⟩) xs ∅
        (Iic h ∩ Iio (B : ℝ)) ∧
      ∃ budget : ℝ, 0 < budget ∧ ∀ (ε : ℕ → ℝ), (∀ k, ε k ∈ Ioo (0 : ℝ) 1) → Tendsto ε atTop (𝓝 0) →
      ∃ (X : ClosedInteriorPresentedTangentWithClosedComparison
          (E := E) (N := N) Z.limit.limit Z.limit.allTimes hb z (-budget)) (κ index : ℕ → ℕ),
        StrictMono κ ∧ Tendsto (ε ∘ κ) atTop (𝓝 0) ∧ StrictMono index ∧
          StrictMono (s ∘ index) ∧
          (∀ n, X.presentation.rowAlmostSelfsimilar n 0 (X.presentation.pole n)
            (ε (κ n)) 1) ∧
          Tendsto X.presentation.unitNashAnchor atTop
            (𝓝 (⨆ r, ambientPointedNashBefore Z.limit.limit Z.limit.allTimes
              (closedLimitInteriorPole Z.limit.limit Z.limit.allTimes hb z) r)) ∧
          (let τ : X.tangent.times := ⟨-1, X.all_times.ge (by norm_num)⟩
           (⨆ r, ambientPointedNashBefore Z.limit.limit Z.limit.allTimes
              (closedLimitInteriorPole Z.limit.limit Z.limit.allTimes hb z) r) =
             (∫ y, distinguishedUnitPotential 4 X.all_times y
               ∂(X.tangent.conjugate.probability τ)) - 2) ∧
          (∀ n, MapsTo (fun t : ℝ => b + t / (X.scale n : ℝ) ^ 2)
              (closedPoleSlab (X.presentation.depth n) 0 (le_refl 0)).carrier
              (closedPoleSlab (Z.presentation.depth (s (index n))) h hh.le).carrier ∧
            X.presentation.metric n = rescaledMetricFamily (Z.presentation.metric (s (index n)))
              ((X.scale n : ℝ) ^ 2)
              (@sq_scale_pos (X.scale n) (X.toClosedInteriorPresentedTangent.scale_nonzero n)) b ∧
            X.presentation.pole n = (xs (some (index n))).val) ∧
          (letI := X.toClosedInteriorPresentedTangent.scale_nonzero
           ∃ S : SelectedInteriorTangentSlices Z.limit.limit Z.limit.allTimes hb z
               X.tangent X.scale,
             S.time ∈ Ioo (-2 : ℝ) (-1) ∧
             HEq S.correspondence (X.comparison.reindex (Option.map S.subseq)) ∧
             ∀ p : X.tangent.flow.Slice ⟨S.time,S.mem_times none⟩,
               Nonempty (S.SourceCentersWithVolume Z.intrinsic p)) := by
  let Q := Z.limit.limit
  have hH := (Z.limit.bounds _ Subset.rfl).concentrated
  have conc : Q.flow.IsHConcentrated (bamlerHn 4) := by simpa only [dim] using hH
  have past := Z.concentrated dim
  have h17 := radius.toUnitSplitStatic
  have hthree := radius.toClosedPastThreeSplitUnitRegularity
  have chart := futureContinuousClosedLimitRegularSliceExistence_of_pole_covers
    (closedTerminalPoleSingularCoverStatement_of_closed_flow_radius_theorems h17 hthree)
    dim hh.le Z.entropyFloor Q Z.limit.futureContinuous conc Z.limit.pole
    ⟨Z.presentation⟩ Z.limit.allTimes hb
  obtain ⟨A⟩ := exists_interiorReferenceChart Q Z.limit.allTimes hb chart
  obtain ⟨s,strict,mem,packet⟩ := Z.presentation.exists_presented_tangent_with_native_entropy dim
    h17 hthree hH Z.limit.allTimes Z.limit.pole hb z
  dsimp only at packet
  obtain ⟨xs,same,approaches,budget,pos,choose⟩ := packet
  refine ⟨s,strict,mem,xs,same,approaches,budget,pos,?_⟩
  intro ε small vanish
  obtain ⟨X,κ,index,mono,zero,idx,indices,tests,anchor,mean,rows⟩ := choose ε small vanish
  let := X.toClosedInteriorPresentedTangent.scale_nonzero
  obtain ⟨S,band,exactMaps⟩ :=
    X.toClosedInteriorPresentedTangent.exists_retained_slices_on_presentation Z.regular_ae
  refine ⟨X,κ,index,mono,zero,idx,indices,tests,anchor,mean,rows,S,band,exactMaps,?_⟩
  intro p
  exact S.exists_retained_centers_with_native_heat_mass_and_ball_volume Z.intrinsic
    X.scale_tendsto past (fun φ t ht x v => ricciTensor_nonnegative_of_curvatureOperator_nonnegative
      _ _ (Z.cone φ t ht x) v) A p

end SelectedScalarLimit
end RicciFlow.VolumeDichotomy
