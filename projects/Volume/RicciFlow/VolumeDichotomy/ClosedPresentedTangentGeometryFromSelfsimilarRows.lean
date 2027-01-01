/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSelfsimilarTangentShrinkingSlices
import RicciFlow.VolumeDichotomy.ClosedPresentedTangentGeometryAtReference

/-! # Use the closed-row shrinking proof in the tangent geometry contract -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- On this same selected tangent the shrinking realization follows from the closed rows.
The remaining geometric inputs are its metric soliton, a spatial cover on one slice,
the metric-to-spacetime regularity implication, and Gaussian detection at the original pole. -/
def ClosedInteriorPresentedTangent.geometry_of_selfsimilar_regular_tangent
    {h b L : ℝ} {Q : MetricFlowPair.{u} (Iic h)} {full : Q.times = Iic h}
    {hb : b < h} {z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩}
    (X : ClosedInteriorPresentedTangent (E := E) (N := N) Q full hb z L)
    (hdim : Module.finrank ℝ E = 4)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (rows : ∀ᶠ i in atTop, X.presentation.rowAlmostSelfsimilar i 0 (X.presentation.pole i) (ε i) 1)
    (hsol : IsMetricSoliton (tangentNegativeFlow X.tangent) (tangentNegativeConjugate X.tangent))
    (s₀ : X.tangent.times) (hs₀ : (s₀ : ℝ) < 0)
    (hcov : MetricSingularSpatialCovers 4 (X.tangent.flow.Slice s₀))
    (hreg : ∀ s : X.tangent.times, (s : ℝ) < 0 →
      ∀ x : X.tangent.flow.Slice s, IsMetricRegularPoint 4 x → X.tangent.flow.IsRegularPoint ⟨s,x⟩)
    (hdetect : ∀ s : X.tangent.times, (s : ℝ) < 0 →
      ∀ R : ShrinkerSliceRealization (I := 𝓡 4) (X.tangent.flow.Slice s),
        isGaussianGradientRicciSoliton (E := EuclideanSpace ℝ (Fin 4))
          R.model.metric R.potential R.sigma →
          Q.flow.IsRegularPoint (closedLimitInteriorPole Q full hb z)) :
    ClosedLimitTangentGeometry (E := E) (N := N) Q full hb z := by
  have conc : X.tangent.flow.IsHConcentrated (bamlerHn 4) := by
    simpa only [hdim] using (X.bounds _ Subset.rfl).concentrated
  have shrink := X.presentation.tangent_shrinking_slices_of_selfsimilar_rows hdim X.all_times X.pole
    conc h17 hthree vanish rows X.future_continuous hreg
  exact X.geometry_of_reference_slice hsol s₀ hs₀ hcov (shrink s₀ hs₀) hreg hdetect

end RicciFlow.VolumeDichotomy
