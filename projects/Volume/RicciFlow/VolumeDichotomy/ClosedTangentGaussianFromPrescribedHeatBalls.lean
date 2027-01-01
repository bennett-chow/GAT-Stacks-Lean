/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PrescribedSliceHeatGeometryDetectsGaussianity
import RicciFlow.VolumeDichotomy.ClosedRetainedMassAtEveryPhysicalCenter
import RicciFlow.VolumeDichotomy.ClosedSelfsimilarTangentShrinkingSlices
import RicciFlow.VolumeDichotomy.ClosedOriginalNativeCompactExhaustion
import RicciFlow.VolumeDichotomy.FullBamlerThreeSplitUnitRadius
import RicciFlow.VolumeDichotomy.ClosedRegularChartEntropyFromClosedRadii

/-! # Gaussianity of the actual closed tangent at one retained smooth time -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The two tests use the actual closed metrics, physical centers and distinguished
kernel measures at one and the same time. The volume coefficient is fixed before
choosing a radius or row. -/
structure ClosedHeatCenterRicciAndVolume (g : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (μ : ℕ → Measure N) : Prop where
  ricci : ∀ β > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ z,
    β ≤ (μ i).real (riemannianClosedBallOf (g i) z 3) → ∀ v : TangentSpace 𝓘(ℝ, E) z,
      -ε * (g i).inner z v v ≤ ricciTensor (g i) z v v
  volume : ∀ β > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ r > (0 : ℝ), ∀ᶠ i in atTop, ∀ z,
    β ≤ (μ i).real (riemannianClosedBallOf (g i) z 3) →
      κ * r^4 ≤ (riemannianVolumeMeasure 𝓘(ℝ, E) N (g i)).real (riemannianBallOf (g i) z r)

set_option maxHeartbeats 1500000 in
-- The native model and its two strict-past presentations share the same slice by reduction.
set_option backward.isDefEq.respectTransparency false in
/-- Chart exhaustion, the source pole and the limiting full-support law are supplied
by the given closed presentation. The only geometric tests left here are closed-row
Ricci pinching and volume growth on balls retaining a prescribed fraction of heat. -/
theorem ClosedNoncollapsedLimitPresentation.gaussian_slice_of_closed_heat_center_tests
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} {L : ℝ}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
    (dim : Module.finrank ℝ E = 4) (radius : BamlerCurvatureRadiusStatement E N)
    (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (future : Q.flow.IsFutureContinuous)
    (s : Q.times) (before : (s : ℝ) < 0)
    (reg : ∀ x : Q.flow.Slice s, Q.flow.IsRegularPoint ⟨s,x⟩)
    (R : ShrinkerSliceRealization (I := 𝓡 4) (Q.flow.Slice s))
    (tests : ClosedHeatCenterRicciAndVolume (fun i => P.metric i s) (P.sliceKernel s)) :
    ∃ Y : ShrinkerSliceRealization (I := 𝓡 4) (Q.flow.Slice s),
      isGaussianGradientRicciSoliton (E := EuclideanSpace ℝ (Fin 4))
        Y.model.metric Y.potential Y.sigma := by
  let S := P.originalOpenPairs none
  have times := P.originalOpenPairs_times full none
  have op : IsOpen S.times := times.symm ▸ isOpen_Iio
  let a : S.times := ⟨s,times.ge before⟩
  have ss := P.original_strict_past_setting full (dim.symm ▸ conc)
  have ord := ss.ordConnected_times none
  have nt := P.originalOpenPairs_nontrivial full none
  have intr := P.original_negative_slice_intrinsic full (dim.symm ▸ conc) future s before
  let one := radius.toUnitSplitStatic
  let three := radius.toClosedPastThreeSplitUnitRegularity
  have native (x : S.flow.Slice a) : S.flow.HasLocalDimension ⟨a,x⟩ 4 := by
    have res : S.flow.IsRegularPoint ⟨a,x⟩ := (isRegularPoint_restrict_iff (F := Q.flow)
      (inter_subset_right : S.times ⊆ Q.times) ord (op.preimage continuous_subtype_val)
      (fun t => isLeftAccumulationTime_of_isOpen op t.2) ⟨a,x⟩).mpr (reg x)
    obtain ⟨φ,nb,⟨⟨y,st⟩,hit⟩⟩ := res
    have same : (st : ℝ) = a := congrArg (fun z : S.flow.SpaceTime => (z.time : ℝ)) hit
    have d := Closing.original_native_regular_chart_dim_four P dim full pole conc one three
      φ y a ⟨same ▸ st.2,nb⟩
    exact ⟨φ,d,nb,⟨(y,st),hit⟩⟩
  let V := goodSliceRealization S.flow ord nt a.2 4
    (Classical.choice (S.nonempty_slice a)) native intr
  let : ConnectedSpace V.model.M := V.connectedSpace intr
  obtain ⟨σ,mono,cover⟩ := P.original_native_compact_exhaustion_of_regular_chart_entropy dim
    full pole conc one three (closedRegularChartEntropyReference_of_closed_radii E N one three)
  have actual := cover a
  dsimp only at actual
  rw [dim] at actual
  obtain ⟨Y,_,gaussian⟩ := V.exists_gaussian_from_closed_heat_centers R
    (S.conjugate.probability a) (S.fullSupport a) (fun i => P.metric i s) (P.sliceKernel s)
    (P.eventually_sliceKernel_probability_at_physical_time s before.le) (by
      intro x K hk
      obtain ⟨A,inside,_⟩ := actual x K hk
      exact ⟨A,inside⟩) tests.ricci tests.volume
  exact ⟨Y,gaussian⟩

end RicciFlow.VolumeDichotomy
