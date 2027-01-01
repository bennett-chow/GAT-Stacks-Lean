/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceComparison
import RicciFlow.VolumeDichotomy.TangentGoodSliceRicci
import RicciFlow.VolumeDichotomy.ConcentratedRegularSliceComparison

/-! # Dimension of every regular chart of the actual closed limit -/

noncomputable section
open Set Function MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- A spatial comparison with the actual closed flow identifies the model
dimension of the selected chart by the derivative of a local diffeomorphism. -/
theorem ClosedNoncollapsedLimitPresentation.regular_has_dimension_four_concentrated
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] (hdim : Module.finrank ℝ E = 4)
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [ConnectedSpace N] [CompactSpace N]
    (hsmooth : ClosedConcentratedRegularSliceComparison E N)
    {h b : ℝ} (hh : 0 ≤ h) {Q : MetricFlowPair.{u} (Iic h)}
    (full : Q.times = Iic h) (hcont : Q.flow.IsFutureContinuous) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4))
    (D : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh b Q) :
    let ι : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
    let F := Q.flow.restrict ι
    ∀ z : F.SpaceTime, F.IsRegularPoint z → F.HasLocalDimension z 4 := by
  intro ι F z hz
  obtain ⟨φ,hnh,⟨⟨y,t⟩,rfl⟩⟩ := hz
  have ht : (t : ℝ) ∈ φ.openTimes := ⟨t.2,hnh⟩
  obtain ⟨c⟩ := hsmooth hdim hh b Q full hcont hpole hH D φ t ht y
  let x : c.domain := ⟨y,c.contains⟩
  have he := ((c.localDiffeo 0).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.finrank_eq
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)) = Module.finrank ℝ E at he
  exact ⟨φ,by simpa using he.trans hdim,hnh,⟨(y,t),rfl⟩⟩

end RicciFlow.VolumeDichotomy
