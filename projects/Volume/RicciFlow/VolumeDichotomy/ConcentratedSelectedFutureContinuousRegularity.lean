/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedPresentation
import RicciFlow.VolumeDichotomy.FutureContinuousPoleRegularity
import RicciFlow.VolumeDichotomy.OriginalInteriorPoleTransfer
import RicciFlow.VolumeDichotomy.ConcentratedRegularLimitDimension
import RicciFlow.VolumeDichotomy.ConcentratedRegularSliceComparison

/-! # Every point of the selected ancient strict-past limit is four-dimensionally regular -/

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

variable {W : CandidateCanonicalLimitWitness (N := N) g f hn o} {μ : M → ℝ → Measure M}
  {p : ℕ → M} {hp : ∀ n, 0 < metricScalarAt g (p n)}
  {h : ℝ} {hh : 0 < h} {hs : ∀ n, h ≤ metricScalarAt g (p n) / 2} {R : ℝ}
  {extra : ℕ → Set M → ℕ → Prop}

namespace SelectedScalarLimit
variable (Z : SelectedScalarLimit W μ p hp hh hs R extra)

/-- Exceptional-time exclusion on the original zero-AVR diagonal, with
the dimensional conclusion for every point of every strict-past slice. -/
theorem all_times_four_regular_of_future_continuous_concentrated [NeZero
    (Module.finrank ℝ E)] [CompactSpace N]
    (hdim : Module.finrank ℝ E = 4)
    (hsmooth : ClosedConcentratedRegularSliceComparison E N)
    (hgeometry : FutureContinuousClosedTangentGeometryStatement E N)
    (hcharts : FutureContinuousClosedLimitRegularSliceExistenceStatement E N)
    (hCMZ : CMZInteriorRescalingStatement (E := E) (N := N))
    (hCN : CarrilloNiFourDimensionalStatement.{u}) :
    ∀ (t : Iio h) (y : Z.limit.strictPast.Slice t),
      Z.limit.strictPast.HasLocalDimension ⟨t, y⟩ 4 := by
  let Q := Z.limit.limit
  intro t y
  apply Z.presentation.regular_has_dimension_four_concentrated hdim hsmooth hh.le
    Z.limit.allTimes
    Z.limit.futureContinuous Z.limit.pole
    (by simpa only [hdim] using (Z.limit.bounds _ Subset.rfl).concentrated)
  apply closedLimitStrictPast_regular_of_all_interior_poles Q Z.limit.allTimes _ t y
  intro b hb z
  exact closedLimit_interior_pole_regular_of_future_continuous hdim hh.le
    Z.entropyFloor Z.entropyFloor Q
    Z.presentation Z.limit.futureContinuous
    (by simpa only [hdim] using (Z.limit.bounds _ Subset.rfl).concentrated)
    Z.limit.pole Z.presentation_all_pole Z.limit.allTimes Z.split
    Z.intrinsic Z.regular_ae (fun φ s ht u v =>
      ricciTensor_nonnegative_of_curvatureOperator_nonnegative _ _ (Z.cone φ s ht u) v)
    hgeometry hcharts hCMZ hCN hb z

end SelectedScalarLimit
end RicciFlow.VolumeDichotomy
