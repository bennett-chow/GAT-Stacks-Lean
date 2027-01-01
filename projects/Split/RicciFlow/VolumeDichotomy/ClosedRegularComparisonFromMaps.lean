/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularDensityExhaustion
import RicciFlow.VolumeDichotomy.RegularSliceDistinguishedVolume

/-! # Common smooth maps and convergence to the actual distinguished density -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (P : PointedRiemannianManifold.{u} (𝓡 4)) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold.{u} (𝓡 4)) : BorelSpace P.M := ⟨rfl⟩
private local instance {X : Type*} [TopologicalSpace X] (U : Opens X) : MeasurableSpace U := borel U
private local instance {X : Type*} [TopologicalSpace X] (U : Opens X) : BorelSpace U := ⟨rfl⟩

/-- Geometric convergence on one increasing family. Its kernel target is
the regular density of the given distinguished conjugate flow. -/
structure ClosedSliceMapsToDensity [NeZero (Module.finrank ℝ E)] [CompactSpace N]
    {h b : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh b Q) (τ : Q.times)
    (R : RiemannianSliceRealization (I := 𝓡 4) (Q.flow.Slice τ))
    (v : R.model.M → ℝ) where
  maps : IncreasingRegularSliceMaps (d := 4) (E := E) R.model.M N
  metric : ∀ j, MetricCInfConvergenceOnCompacts
    (fun i => localPullMetric (P.metric (maps.seq (j+i)) τ.val) (maps.tailMap j i)
      (maps.tailMap_localDiffeo j i))
    (R.model.metric.restrictOpen (maps.domain j)) (R.model.metric.restrictOpen (maps.domain j))
  kernel : ∀ j, TendstoLocallyUniformly
    (fun i y => P.sliceKernelDensity τ.val (maps.seq (j+i)) (maps.tailMap j i y))
    (fun y : maps.domain j => v y.val) atTop

/-- Smooth convergence of the pullback metrics and convergence of the actual
densities to the distinguished density along those same maps. The family is
chosen before the requested compact set and its center. -/
def ClosedFourDimensionalIncreasingMapConvergence (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (N : Type u)
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [ConnectedSpace N] : Prop :=
  ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
    ∀ {h : ℝ} (hh : 0 < h) (b : ℝ) (Q : MetricFlowPair.{u} (Iic h))
      (full : Q.times = Iic h), Q.flow.IsFutureContinuous → Q.HasSingletonSlice h →
    ∀ D : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh.le b Q,
      let ι : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
      let F := Q.flow.restrict ι
      ∀ (t : ℝ) (ht : t < h),
      let τ : Q.times := ⟨t,full.ge ht.le⟩
      ∀ (p : F.Slice ⟨t,ht⟩) (hintr : F.IsIntrinsicAt ⟨t,ht⟩)
        (hreg : ∀ x : F.Slice ⟨t,ht⟩, F.HasLocalDimension ⟨⟨t,ht⟩,x⟩ 4),
      let R := goodSliceRealization F ordConnected_Iio
        (show (Iio h).Nontrivial from
          ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩)
        ht 4 p hreg hintr
      Nonempty (ClosedSliceMapsToDensity D τ R
        (fun x => distinguishedStrictPastDensity full ⟨⟨t,ht⟩,R.identify x⟩))

/-- Identification of the native measure is derived. What the smooth
convergence theorem must supply is the one family of growing maps and
convergence of the actual pulled-back metric and kernel density on it. -/
theorem closedRegularSliceExhaustion_of_increasing_maps
    (H : ClosedFourDimensionalIncreasingMapConvergence E N) :
    ClosedFourDimensionalRegularSliceExhaustion E N := by
  apply closedRegularSliceExhaustion_of_realized_density
  intro _ _ hdim h hh b Q full hcont hpole D ι F t ht τ p hintr hreg R
  obtain ⟨A⟩ := H hdim hh b Q full hcont hpole D t ht p hintr hreg
  refine ⟨{
    maps := A.maps
    metric := A.metric
    kernel := A.kernel
    density := fun j (y : A.maps.domain j) =>
      distinguishedStrictPastDensity full ⟨⟨t,ht⟩,R.identify y.val⟩
    limitMeasure := ?_ }⟩
  intro j
  let : SigmaCompactSpace (A.maps.domain j) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (isSigmaCompact_of_isOpen (𝓡 4) (A.maps.domain j).isOpen)
  apply comap_chart_density_on_open R.model.metric (A.maps.domain j) _
    R.measurableEquiv.measurableEmbedding
    (fun y => ENNReal.ofReal (distinguishedStrictPastDensity full ⟨⟨t,ht⟩,R.identify y⟩))
  exact goodSliceRealization_distinguished_density Q full ht p hintr hreg

end RicciFlow.VolumeDichotomy
