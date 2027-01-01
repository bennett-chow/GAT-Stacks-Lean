/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedTangentSourceVolumeAtAllRadii
import RicciFlow.VolumeDichotomy.SelectedPresentation
import RicciFlow.VolumeDichotomy.ClosedTangentGeometryFromGoodClosedLimits
import RicciFlow.VolumeDichotomy.ClosedOriginalRadiusSingularDimension
import RicciFlow.VolumeDichotomy.ClosedPoleCoversRegularTimes
import RicciFlow.VolumeDichotomy.FullBamlerThreeSplitUnitRadius

/-! # Source volume at a supplied interior tangent of the selected scalar limit -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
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

/-- At every interior pole of the selected scalar limit, choose an actual closed-source
tangent, a regular shrinking slice and source representatives of its metric basepoint.
The same rows carry positive heat mass and Euclidean-order ball volume up to the
original length scale. All of these choices precede the pointed smooth comparison. -/
theorem exists_interior_tangent_with_source_volume [CompactSpace N] [NeZero (Module.finrank ℝ E)]
    (dim : Module.finrank ℝ E = 4) (radius : BamlerCurvatureRadiusStatement E N)
    (trajectories : ClosedSelfsimilarTrajectoryRegularityStatement E N)
    {b : ℝ} (hb : b < h)
    (z : (closedLimitInteriorPast Z.limit.limit Z.limit.allTimes hb).Slice ⟨0, by simp⟩) :
    ∃ D : ClosedLimitTangentGeometry (E := E) (N := N) Z.limit.limit Z.limit.allTimes hb z,
      let := D.scale_nonzero
      ∃ (S : SelectedInteriorTangentSlices Z.limit.limit Z.limit.allTimes hb z D.tangent D.scale)
        (R : ShrinkerSliceRealization (I := 𝓡 4) (D.tangent.flow.Slice ⟨S.time,S.mem_times none⟩)),
        (∀ x : D.tangent.flow.Slice ⟨S.time,S.mem_times none⟩,
          D.tangent.flow.IsRegularPoint ⟨⟨S.time,S.mem_times none⟩,x⟩) ∧
        Nonempty (S.SourceCentersWithVolume Z.intrinsic (R.identify R.model.basepoint)) := by
  let Q := Z.limit.limit
  have h17 := radius.toUnitSplitStatic
  have hthree := radius.toClosedPastThreeSplitUnitRegularity
  have hH : Q.flow.IsHConcentrated (bamlerHn 4) := by
    simpa only [dim] using (Z.limit.bounds _ Subset.rfl).concentrated
  have geometry := futureContinuousClosedTangentGeometry_of_selfsimilar_trajectories
    h17 hthree trajectories
  obtain ⟨D⟩ := geometry dim hh.le Z.entropyFloor Q Z.limit.futureContinuous hH
    Z.limit.pole ⟨Z.presentation⟩ Z.limit.allTimes hb z
  let := D.scale_nonzero
  obtain ⟨S⟩ := exists_selectedInteriorTangentSlices Q Z.limit.allTimes hb z D.tangent
    D.all_times D.scale D.scale_tendsto D.isTangent Z.regular_ae
  have conc : Z.limit.strictPast.IsHConcentrated (bamlerHn 4) :=
    IsHConcentrated.restrict Q.flow hH _
  have metricRegular := (Z.split.atInteriorTime hb).tangent_metricRegular_all_negative_slices
    z D.tangent D.scale (interiorPastFlow_concentrated Z.limit.strictPast conc hb)
    D.isTangent 4 D.spatial_covers D.soliton ⟨S.time,S.mem_times none⟩ S.negative
  obtain ⟨R⟩ := D.shrinking_slice ⟨S.time,S.mem_times none⟩ S.negative metricRegular
  have chart := futureContinuousClosedLimitRegularSliceExistence_of_pole_covers
    (closedTerminalPoleSingularCoverStatement_of_closed_flow_radius_theorems h17 hthree)
    dim hh.le Z.entropyFloor Q Z.limit.futureContinuous hH Z.limit.pole
    ⟨Z.presentation⟩ Z.limit.allTimes hb
  obtain ⟨A⟩ := exists_interiorReferenceChart Q Z.limit.allTimes hb chart
  refine ⟨D,S,R,fun x => D.regular_spacetime _ S.negative x (metricRegular x),?_⟩
  exact S.exists_retained_centers_with_native_heat_mass_and_ball_volume Z.intrinsic
    D.scale_tendsto conc (fun φ s ht x v => ricciTensor_nonnegative_of_curvatureOperator_nonnegative
      _ _ (Z.cone φ s ht x) v) A (R.identify R.model.basepoint)

end SelectedScalarLimit
end RicciFlow.VolumeDichotomy
