/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianAtUnitAge
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianDistinguishedMean
import RicciFlow.VolumeDichotomy.TangentRegularityHomothety

/-! # Detection of the regular original pole by the selected Gaussian tangent -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- A Gaussian realization at any negative time of this good tangent forces the
original pole to be spacetime regular. The entropy anchor refers to the original pole,
and the actual distinguished probability on the tangent fixes its additive normalization. -/
theorem ClosedNoncollapsedLimitPresentation.original_regular_of_selected_gaussian_tangent
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (pole : Q.HasSingletonSlice h)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N) {b Y : ℝ} {hb : b < h}
    {z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩}
    (X : ClosedInteriorPresentedTangent (E := E) (N := N) Q full hb z Y)
    (hsol : IsMetricSoliton (tangentNegativeFlow X.tangent) (tangentNegativeConjugate X.tangent))
    (anchors : Tendsto X.presentation.unitNashAnchor atTop
      (𝓝 (⨆ r, ambientPointedNashBefore Q full (closedLimitInteriorPole Q full hb z) r)))
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (rows : ∀ᶠ i in atTop, X.presentation.rowAlmostSelfsimilar i 0 (X.presentation.pole i) (ε i) 1)
    (hreg : ∀ t : X.tangent.times, (t : ℝ) < 0 →
      ∀ y : X.tangent.flow.Slice t, IsMetricRegularPoint 4 y → X.tangent.flow.IsRegularPoint ⟨t,y⟩)
    (s : X.tangent.times) (hs : (s : ℝ) < 0)
    (R : ShrinkerSliceRealization (I := 𝓡 4) (X.tangent.flow.Slice s))
    (gaussian : isGaussianGradientRicciSoliton (E := EuclideanSpace ℝ (Fin 4))
      R.model.metric R.potential R.sigma) :
    Q.flow.IsRegularPoint (closedLimitInteriorPole Q full hb z) := by
  let τ : X.tangent.times := ⟨-1,X.all_times.ge (by norm_num)⟩
  have chart (y : X.tangent.flow.Slice s) : IsMetricRegularPoint 4 y := by
    let M := { R.model with basepoint := R.identify.symm y }
    refine ⟨M,R.identify,R.toRiemannianSliceRealization.homeomorph.isOpenEmbedding,
      R.identify.apply_symm_apply y,?_⟩
    exact fun _ => ⟨univ,univ_mem,fun a _ b _ => R.edist_eq a b⟩
  have tc : X.tangent.flow.IsHConcentrated (bamlerHn 4) := by
    simpa only [dim] using (X.bounds _ Subset.rfl).concentrated
  have neg : (τ : ℝ) < 0 := by change (-1 : ℝ) < 0; norm_num
  have regular (y : X.tangent.flow.Slice τ) : X.tangent.flow.IsRegularPoint ⟨τ,y⟩ :=
    hreg τ neg y (metricSoliton_metricRegular_all_slices hsol 4 ⟨s,s.2,hs⟩
      chart ⟨τ,τ.2,neg⟩ y)
  apply P.original_regular_of_gaussian_tangent_at_unit_age dim full pole conc h17 hthree X
    hsol anchors _ s hs R gaussian
  change Nonempty (X.tangent.flow.Slice τ ≃ᵢ EuclideanSpace ℝ (Fin 4)) → _
  rintro ⟨euclidean⟩
  exact X.presentation.distinguished_unit_mean_of_regular_euclidean_slice dim X.all_times X.pole
    tc h17 hthree vanish rows X.future_continuous regular euclidean

end RicciFlow.VolumeDichotomy
