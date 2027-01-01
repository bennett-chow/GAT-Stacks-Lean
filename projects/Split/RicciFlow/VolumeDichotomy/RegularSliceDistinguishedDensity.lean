/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceCompactMass
import RicciFlow.Bamler.MetricFlow.FlowBoxConjugateMeasure

/-! # The distinguished density in the prescribed strict-past regular chart

Bamler II, Theorem 9.12(d), identifies the chart density of a conjugate
heat flow. Applied to the restriction of the given distinguished flow, its
slice probability is definitionally the original probability at that time.
-/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] borelOf
private local instance {X : Type*} [TopologicalSpace X] (U : Opens X) : MeasurableSpace U := borel U
private local instance {X : Type*} [TopologicalSpace X] (U : Opens X) : BorelSpace U := ⟨rfl⟩

/-- Pull a given density identity to an open metric restriction. -/
theorem comap_chart_density_on_open {d : ℕ} {D : Type*} [TopologicalSpace D]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) D] [IsManifold (𝓡 d) ∞ D]
    [T2Space D] [SigmaCompactSpace D] (g : SmoothRiemannianMetric (𝓡 d) D)
    (U : Opens D) [SigmaCompactSpace U] {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {φ : D → X} (hφ : MeasurableEmbedding φ) (v : D → ℝ≥0∞)
    (hμ : μ.comap φ = (riemannianVolumeMeasure (𝓡 d) D g).withDensity v) :
    μ.comap (φ ∘ (Subtype.val : U → D)) =
      (riemannianVolumeMeasure (𝓡 d) U (g.restrictOpen U)).withDensity
        (fun y => v y.val) := by
  let : BorelSpace D := ⟨rfl⟩
  have ι := U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel U)
  ext S hS
  calc
    _ = μ ((φ ∘ (Subtype.val : U → D)) '' S) := (hφ.comp ι).comap_apply μ S
    _ = _ := ?_
  rw [Set.image_comp, ← hφ.comap_apply μ, hμ]
  calc
    _ = ∫⁻ x in (Subtype.val : U → D) '' S, v x ∂riemannianVolumeMeasure (𝓡 d) D g :=
      withDensity_apply v (ι.measurableSet_image' hS)
    _ = ∫⁻ x in S, v x.val ∂riemannianVolumeMeasure (𝓡 d) U (g.restrictOpen U) := by
      apply DifferentialGeometry.Geometry.Measure.setLIntegral_image_of_injective_local_isometry
        (g.restrictOpen U) g Subtype.val (isLocalDiffeomorph_subtype_val U) Subtype.val_injective
      intro x a b
      rw [mfderiv_subtype_val_apply,mfderiv_subtype_val_apply]
      exact SmoothRiemannianMetric.restrictOpen_inner g U x a b
    _ = _ := (withDensity_apply (fun y : U => v y.val) hS).symm

variable {h : ℝ} {Q : MetricFlowPair.{u} (Iic h)}
  (full : Q.times = Iic h)
private abbrev strictIncl : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self

/-- The distinguished strict-past heat density is intrinsic to the given
pair. No subsequence or density chosen by a compactness argument occurs. -/
def distinguishedStrictPastDensity : (Q.flow.restrict (strictIncl full)).SpaceTime → ℝ :=
  let F := Q.flow.restrict (strictIncl full)
  let μ := Q.conjugate.restrict Q.flow (strictIncl full)
  regularPartConjugateDensity (F := F) (Subset.rfl : Iio h ⊆ Iio h) ordConnected_Iio
    (μ.restrict F Subset.rfl)

variable (φ : (Q.flow.restrict (strictIncl full)).RegularChart)
  (t : ℝ) (ht : t ∈ φ.openTimes)
private abbrev strictTime : Q.times := ⟨t,strictIncl full (φ.times_subset ht.1)⟩

/-- The measure in the related development's limit field when the row densities converge to
the distinguished regular-part density. Every open subdomain is allowed. -/
theorem strictPast_chart_measure_eq_distinguished_density (U : Opens φ.Carrier) :
    letI : SigmaCompactSpace U :=
      isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_of_isOpen (𝓡 φ.dim) U.isOpen)
    (Q.conjugate.probability (strictTime full φ t ht) :
      Measure (Q.flow.Slice (strictTime full φ t ht))).comap
        (φ.slice ⟨t,ht.1⟩ ∘ (Subtype.val : U → φ.Carrier)) =
      (riemannianVolumeMeasure (𝓡 φ.dim) U ((φ.metric t).restrictOpen U)).withDensity
      (fun y => ENNReal.ofReal
        (distinguishedStrictPastDensity full (φ.toSpaceTime (y.val,⟨t,ht.1⟩)))) := by
  let : SigmaCompactSpace U :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_of_isOpen (𝓡 φ.dim) U.isOpen)
  let F := Q.flow.restrict (strictIncl full)
  let μ := Q.conjugate.restrict Q.flow (strictIncl full)
  apply comap_chart_density_on_open (φ.metric t) U _
    (φ.measurableEmbedding_slice_of_sigmaCompact ht.1)
    (fun y => ENNReal.ofReal (distinguishedStrictPastDensity full (φ.toSpaceTime (y,⟨t,ht.1⟩))))
  exact comap_eq_withDensity_regularPartConjugateDensity (F := F)
    (Subset.rfl : Iio h ⊆ Iio h) ordConnected_Iio (μ.restrict F Subset.rfl)
    (fun s hs => by obtain ⟨r,h₁,h₂⟩ := exists_between (show s < h from hs); exact ⟨r,h₂,h₁⟩)
    φ ht (φ.times_subset ht.1)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Convergence of the *actual* source density to the *named* distinguished
density on the same metric embeddings suffices for all compact masses. -/
def ClosedNoncollapsedLimitPresentation.regularSliceComparison_of_distinguished_density
    {b : ℝ} {hh : 0 ≤ h}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh b Q)
    (x : φ.Carrier) (U : Opens φ.Carrier) (hx : x ∈ U)
    (s : ℕ → ℕ) (hs : StrictMono s) (embed : ℕ → U → N)
    (hdiff : ∀ i, IsLocalDiffeomorph (𝓡 φ.dim) 𝓘(ℝ, E) ∞ (embed i))
    (hinj : ∀ i, Injective (embed i))
    (hmetric : MetricCInfConvergenceOnCompacts
      (fun i => localPullMetric (P.metric (s i) t) (embed i) (hdiff i))
      ((φ.metric t).restrictOpen U) ((φ.metric t).restrictOpen U))
    (hw : TendstoLocallyUniformly (fun i y => P.sliceKernelDensity t (s i) (embed i y))
      (fun y : U => distinguishedStrictPastDensity full (φ.toSpaceTime (y.val,⟨t,ht.1⟩))) atTop) :
    RegularSliceComparison (φ.metric t) x (fun i => P.metric i t) (P.sliceKernel t)
      (fun C => (Q.conjugate.probability (strictTime full φ t ht) :
        Measure (Q.flow.Slice (strictTime full φ t ht))).real (φ.slice ⟨t,ht.1⟩ '' C)) :=
  P.regularSliceComparison_of_density full φ t ht x U hx s hs embed hdiff hinj hmetric _
    hw (strictPast_chart_measure_eq_distinguished_density full φ t ht U)

end RicciFlow.VolumeDichotomy
