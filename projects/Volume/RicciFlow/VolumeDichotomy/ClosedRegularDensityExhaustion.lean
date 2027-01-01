/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceIncreasingMaps

/-! # The regular-slice exhaustion on the distinguished closed presentation -/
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

/-- The one-time geometric data in Bamler III, §15.1 and II, Theorem 9.31.
The only measures here are the given distinguished probability and the
actual kernel densities of its presenting closed rows. -/
structure ClosedRealizedSliceDensityData [NeZero (Module.finrank ℝ E)] [CompactSpace N]
    {h b : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh b Q)
    (τ : Q.times) (R : RiemannianSliceRealization (I := 𝓡 4) (Q.flow.Slice τ)) where
  maps : IncreasingRegularSliceMaps (d := 4) (E := E) R.model.M N
  density : ∀ j, maps.domain j → ℝ
  metric : ∀ j, MetricCInfConvergenceOnCompacts
    (fun i => localPullMetric (P.metric (maps.seq (j+i)) τ.val) (maps.tailMap j i)
      (maps.tailMap_localDiffeo j i))
    (R.model.metric.restrictOpen (maps.domain j)) (R.model.metric.restrictOpen (maps.domain j))
  kernel : ∀ j, TendstoLocallyUniformly
    (fun i y => P.sliceKernelDensity τ.val (maps.seq (j+i)) (maps.tailMap j i y)) (density j) atTop
  limitMeasure : ∀ j, letI : SigmaCompactSpace (maps.domain j) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_of_isOpen (𝓡 4) (maps.domain j).isOpen)
    (Q.conjugate.probability τ : Measure (Q.flow.Slice τ)).comap
      (R.identify ∘ (Subtype.val : maps.domain j → R.model.M)) =
      (riemannianVolumeMeasure (𝓡 4) (maps.domain j)
        (R.model.metric.restrictOpen (maps.domain j))).withDensity
        (fun x => ENNReal.ofReal (density j x))

/-- Passage to the exact native exhaustion at an interior time. Source
density continuity follows from the exhausting time slabs. -/
theorem ClosedRealizedSliceDensityData.exists_comparison
    [NeZero (Module.finrank ℝ E)] [CompactSpace N]
    {h b : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    {P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh b Q}
    {τ : Q.times} {R : RiemannianSliceRealization (I := 𝓡 4) (Q.flow.Slice τ)}
    (A : ClosedRealizedSliceDensityData P τ R) (ht : τ.val < h)
    (x : R.model.M) (K : Set R.model.M) (hK : IsCompact K) :
    ∃ c : RegularSliceComparison R.model.metric x (fun i => P.metric i τ.val) (P.sliceKernel τ.val)
      (fun C => (Q.conjugate.probability τ : Measure (Q.flow.Slice τ)).real (R.identify '' C)),
      K ⊆ c.domain := by
  apply A.maps.exists_comparison_covering_compact R.model.metric (fun i => P.metric i τ.val)
    (P.sliceKernel τ.val) (P.sliceKernelDensity τ.val) A.density
    (fun n => P.sliceKernel_eq_withDensity ht (A.maps.seq n))
    (P.eventually_continuous_sliceKernelDensity ht A.maps.seq A.maps.strict)
    A.metric A.kernel _ R.identify R.measurableEquiv.measurableEmbedding A.limitMeasure x K hK

/-- Geometric smooth-map and density input for all wholly regular intrinsic slices. -/
def ClosedFourDimensionalRealizedDensityStatement (E : Type*) [NormedAddCommGroup E]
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
      Nonempty (ClosedRealizedSliceDensityData D τ R)

/-- The actual common maps, metric and density convergence and limit measure
identification supply the exhaustion expected by the original consumer. -/
theorem closedRegularSliceExhaustion_of_realized_density
    (H : ClosedFourDimensionalRealizedDensityStatement E N) :
    ClosedFourDimensionalRegularSliceExhaustion E N := by
  intro _ _ hdim h hh b Q full hcont hpole D ι F t ht τ p hintr hreg R x K hK
  obtain ⟨A⟩ := H hdim hh b Q full hcont hpole D t ht p hintr hreg
  exact A.exists_comparison ht x K hK

end RicciFlow.VolumeDichotomy
