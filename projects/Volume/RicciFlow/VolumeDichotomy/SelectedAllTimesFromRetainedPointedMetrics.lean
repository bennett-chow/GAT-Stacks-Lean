/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedPresentation
import RicciFlow.VolumeDichotomy.InteriorPoleFromRetainedPointedMetrics
import RicciFlow.VolumeDichotomy.OriginalInteriorPoleTransfer
import RicciFlow.VolumeDichotomy.ConcentratedRegularLimitDimension
import RicciFlow.VolumeDichotomy.ConcentratedRegularSliceComparison

/-! # From retained pointed metrics to four-dimensional regularity at every selected time -/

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

/-- To rule out exceptional times on this scalar diagonal it suffices to
compare pointed metrics at one chosen tangent per original interior pole.
The needed lower bound on native heat-ball mass comes from the very
correspondence used to select that tangent. -/
theorem all_times_four_regular_of_retained_pointed_metrics [NeZero (Module.finrank ℝ E)]
    [CompactSpace N] (hdim : Module.finrank ℝ E = 4)
    (hsmooth : ClosedConcentratedRegularSliceComparison E N)
    (hcharts : FutureContinuousClosedLimitRegularSliceExistenceStatement E N)
    (comparison : ∀ (b : ℝ) (hb : b < h),
      ∀ z : (closedLimitInteriorPast Z.limit.limit Z.limit.allTimes hb).Slice ⟨0, by simp⟩,
        ∃ D : ClosedLimitTangentGeometry (E := E) (N := N) Z.limit.limit Z.limit.allTimes hb z,
          D.HasRetainedPointedMetricComparisons Z.intrinsic) :
    ∀ (t : Iio h) (y : Z.limit.strictPast.Slice t),
      Z.limit.strictPast.HasLocalDimension ⟨t,y⟩ 4 := by
  let Q := Z.limit.limit
  have conc : Q.flow.IsHConcentrated (bamlerHn 4) := by
    simpa only [hdim] using (Z.limit.bounds _ Subset.rfl).concentrated
  intro t y
  apply Z.presentation.regular_has_dimension_four_concentrated hdim hsmooth hh.le
    Z.limit.allTimes Z.limit.futureContinuous Z.limit.pole conc
  apply closedLimitStrictPast_regular_of_all_interior_poles Q Z.limit.allTimes _ t y
  intro b hb z
  obtain ⟨D,metrics⟩ := comparison b hb z
  have chart := hcharts hdim hh.le Z.entropyFloor Q Z.limit.futureContinuous conc Z.limit.pole
    ⟨Z.presentation⟩ Z.limit.allTimes hb
  exact closedLimit_interior_pole_regular_of_retained_pointed_metrics Q Z.limit.allTimes Z.split
    (IsHConcentrated.restrict Q.flow conc _) Z.intrinsic Z.regular_ae
    (fun φ s ht x v => ricciTensor_nonnegative_of_curvatureOperator_nonnegative _ _
      (Z.cone φ s ht x) v) hb z D chart metrics

end SelectedScalarLimit
end RicciFlow.VolumeDichotomy
