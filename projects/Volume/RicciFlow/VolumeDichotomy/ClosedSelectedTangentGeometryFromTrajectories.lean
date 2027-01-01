/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSelectedGaussianTangentDetectsOriginalPole
import RicciFlow.VolumeDichotomy.ClosedTangentSpatialCoversFromTrajectoryDrift

/-! # Tangent geometry from the coherent soliton trajectories and unit entropy -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open Metric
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

/-- For the selected tangent with the original zero-age entropy, a single soliton action,
its first moments on dense trajectories, and metric-to-spacetime regularity suffice for
the original tangent-geometry contract. Gaussian detection uses the distinguished probability. -/
def ClosedNoncollapsedLimitPresentation.geometry_of_selected_tangent_and_trajectory_drift
    {h b L Y : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)} {full : Q.times = Iic h}
    {hb : b < h} {z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (pole : Q.HasSingletonSlice h) (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (X : ClosedInteriorPresentedTangent (E := E) (N := N) Q full hb z Y)
    (hdim : Module.finrank ℝ E = 4)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (rows : ∀ᶠ i in atTop, X.presentation.rowAlmostSelfsimilar i 0 (X.presentation.pole i) (ε i) 1)
    (anchors : Tendsto X.presentation.unitNashAnchor atTop
      (𝓝 (⨆ r, ambientPointedNashBefore Q full (closedLimitInteriorPole Q full hb z) r)))
    {hI : IsSolitonTimes (X.tangent.times ∩ Iio (0 : ℝ))}
    {M : Type u} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (S : SolitonModel hI (tangentNegativeFlow X.tangent) (tangentNegativeConjugate X.tangent) M)
    (o : M) (Z : Set M) (dense : Dense Z)
    (drift : ∀ k : ℕ, ∃ D : ℝ≥0, ∀ (s t : ↥(X.tangent.times ∩ Iio (0 : ℝ))) (hst : s ≤ t),
      (s : ℝ) ∈ Icc (-3) (-1) → (t : ℝ) ∈ Icc (-2) (-1) → ∀ x ∈ ball o k ∩ Z,
        (∫⁻ z, edist (S.phiInv s x) z ∂X.tangent.flow.kernel
          ⟨s,s.2.1⟩ ⟨t,t.2.1⟩ hst (S.phiInv t x)) ≤
          (D * NNReal.sqrt (Real.toNNReal ((t : ℝ) - s)) : ℝ≥0∞))
    (hreg : ∀ s : X.tangent.times, (s : ℝ) < 0 →
      ∀ x : X.tangent.flow.Slice s, IsMetricRegularPoint 4 x → X.tangent.flow.IsRegularPoint ⟨s,x⟩)
    : ClosedLimitTangentGeometry (E := E) (N := N) Q full hb z := by
  have tc : X.tangent.flow.IsHConcentrated (bamlerHn 4) := by
    simpa only [hdim] using (X.bounds _ Subset.rfl).concentrated
  have hsol : IsMetricSoliton (tangentNegativeFlow X.tangent)
      (tangentNegativeConjugate X.tangent) := ⟨hI,M,_,_,_,⟨S⟩⟩
  let τ : X.tangent.times := ⟨-1,X.all_times.ge (by norm_num)⟩
  have early : (τ : ℝ) < 0 := by change (-1 : ℝ) < 0; norm_num
  have covers := X.presentation.tangent_spatial_covers_of_dense_trajectory_drift hdim X.all_times
    X.pole tc h17 hthree S o Z dense drift
  exact X.geometry_of_selfsimilar_regular_tangent hdim h17 hthree vanish rows hsol τ early
    (covers τ early) hreg (P.original_regular_of_selected_gaussian_tangent hdim full pole conc
      h17 hthree X hsol anchors vanish rows hreg)

end RicciFlow.VolumeDichotomy
