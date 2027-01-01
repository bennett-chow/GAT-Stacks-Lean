/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.CanonicalVolume
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.Regular
import RicciFlow.Analysis.Integration.Measure.RiemannianChartVolume
import RicciFlow.Analysis.Heat.SmoothKernelMeasure
import DifferentialGeometry.Geometry.Measure.LocalIsometry

/-! # Orbifold volume on the regular locus and the isolated exceptional fibers -/
noncomputable section
open Set Function MeasureTheory Topology Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal
attribute [local instance 2] borelOf borelSpace_borelOf

namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [TopologicalSpace X] [T3Space X] [SecondCountableTopology X]
  {A : Atlas X} (g : RiemannianMetric A)

private local instance : MeasurableSpace A.regularOpen := borel _
private local instance : BorelSpace A.regularOpen := ⟨rfl⟩
private local instance : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _

/-- The canonical orbifold measure on all regular points pulls back to ordinary
Riemannian volume of the metric glued from the centered degree-one charts. -/
theorem regular_volume_comap :
    g.volume.comap (Subtype.val : A.regularOpen → X) =
      riemannianVolumeMeasure model A.regularOpen g.regularMetric := by
  let ι := (Subtype.val : A.regularOpen → X)
  have hm : MeasurableEmbedding ι :=
    @IsOpenEmbedding.measurableEmbedding A.regularOpen X _ (borel _) ⟨rfl⟩ _ (borel _) ⟨rfl⟩
      _ A.regularOpen.isOpen.isOpenEmbedding_subtypeVal
  suffices (g.volume.comap ι).restrict univ =
      (riemannianVolumeMeasure model A.regularOpen g.regularMetric).restrict univ by
    simpa only [Measure.restrict_univ,ι] using this
  apply restrict_eq_of_locally_eq MeasurableSet.univ
  intro x _
  let : MeasurableSpace (A.chart x.val).Domain := borel _
  let : BorelSpace (A.chart x.val).Domain := ⟨rfl⟩
  let π := A.regularParam x
  have hπ := A.isOpenEmbedding_regularParam x
  refine ⟨range π,hπ.isOpen_range,⟨(A.chart x.val).origin,A.regularParam_origin x⟩,?_⟩
  intro D hD hsub
  have he : π '' (π ⁻¹' D) = D := image_preimage_eq_of_subset hsub
  have hv := riemannianVolumeMeasure_image_eq_of_injective_local_isometry (g.lift x.val)
    g.regularMetric π (A.regularParam_local x) hπ.injective
    (fun z v w => (g.regularMetric_param x z v w).symm) (hπ.continuous.measurable hD)
  rw [he] at hv
  have hX : ι '' D ⊆ range (A.chart x.val).project := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz⟩ := hsub hy
    exact ⟨z,congrArg ι hz⟩
  have hpre : (A.chart x.val).project ⁻¹' (ι '' D) = π ⁻¹' D := by
    ext z
    change ι (π z) ∈ ι '' D ↔ π z ∈ D
    exact hm.injective.mem_set_image
  let : Subsingleton (A.chart x.val).group := x.property
  have hcard := Nat.card_eq_one_iff_unique.mpr
    (show Subsingleton (A.chart x.val).group ∧ Nonempty (A.chart x.val).group from
      ⟨inferInstance,inferInstance⟩)
  rw [hm.comap_apply,g.hasVolume_volume x.val _ (hm.measurableSet_image.mpr hD) hX,hpre,hcard]
  simpa only [Nat.cast_one,div_one] using hv

/-- Every Borel subset of the regular manifold has its actual orbifold volume. -/
theorem regular_volume_image (D : Set A.regularOpen) :
    g.volume (Subtype.val '' D) =
      riemannianVolumeMeasure model A.regularOpen g.regularMetric D := by
  have h := congrArg (fun μ : Measure A.regularOpen => μ D) g.regular_volume_comap
  have he : MeasurableEmbedding (Subtype.val : A.regularOpen → X) :=
    @IsOpenEmbedding.measurableEmbedding A.regularOpen X _ (borel _) ⟨rfl⟩ _ (borel _) ⟨rfl⟩
      _ A.regularOpen.isOpen.isOpenEmbedding_subtypeVal
  exact (he.comap_apply g.volume D).symm.trans h

end BryantOrbifold.RiemannianMetric
