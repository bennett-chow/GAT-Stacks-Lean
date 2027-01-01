/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceDistinguishedDensity
import RicciFlow.VolumeDichotomy.GlobalRegularComparison
import RicciFlow.Geometry.Measure.ComapWithDensityLocal

/-! # Distinguished mass on the whole smooth time slice

Use each chart's actual measure formula for the same distinguished heat
flow, and the fact that its inclusion is a local isometry for the glued
metric. Agreement on chart neighborhoods determines the Borel measure.
-/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] borelOf

/-- Global chart-density identification on the canonical smooth slice. -/
theorem comap_toSlice_distinguished_density {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hlater : ∀ s ∈ I, ∃ r ∈ I, s < r)
    (μ : F.ConjugateHeatFlow) {t : ℝ} (ht : t ∈ I) (d : ℕ) :
    letI : SigmaCompactSpace (SliceManifold F t d) := SliceManifold.sigmaCompactSpace hI hIn
    (μ.probability ⟨t,ht⟩ : Measure (F.Slice ⟨t,ht⟩)).comap (SliceManifold.toSlice (n := d) ht) =
      (riemannianVolumeMeasure (𝓡 d) (SliceManifold F t d) (SliceManifold.metric F t d)).withDensity
        (fun x => ENNReal.ofReal (regularPartConjugateDensity (F := F) (Subset.rfl : I ⊆ I) hI
          (μ.restrict F Subset.rfl) ((x : F.regularPart) : F.SpaceTime))) := by
  let : SigmaCompactSpace (SliceManifold F t d) := SliceManifold.sigmaCompactSpace hI hIn
  let : BorelSpace (SliceManifold F t d) := ⟨rfl⟩
  let e := SliceManifold.toSlice (F := F) (n := d) ht
  let ν := (μ.probability ⟨t,ht⟩ : Measure (F.Slice ⟨t,ht⟩))
  let G := SliceManifold.metric F t d
  let V := riemannianVolumeMeasure (𝓡 d) (SliceManifold F t d) G
  let ρ := fun x : SliceManifold F t d => ENNReal.ofReal
    (regularPartConjugateDensity (F := F) (Subset.rfl : I ⊆ I) hI
      (μ.restrict F Subset.rfl) ((x : F.regularPart) : F.SpaceTime))
  have he : MeasurableEmbedding e := SliceManifold.measurableEmbedding_toSlice hI hIn ht
  apply RicciFlow.Geometry.Measure.eq_of_forall_mem_nhds_restrict_eq
  intro z
  obtain ⟨φ,hφ,a,rfl⟩ := z.exists_eq_toSliceManifold
  let : BorelSpace φ.Carrier := ⟨rfl⟩
  let j := φ.toSliceManifold hφ.1 hφ.2
  have hj : MeasurableEmbedding j :=
    (φ.isOpenEmbedding_toSliceManifold hφ.1 hφ.2).measurableEmbedding
  refine ⟨range j,(φ.isOpen_range_toSliceManifold hφ.1 hφ.2).mem_nhds (mem_range_self a),?_⟩
  have hν : (ν.comap e).comap j =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity (ρ ∘ j) := by
    rw [Measure.comap_comap hj.measurableSet_image' he.injective he.measurableSet_image',
      show e ∘ j = φ.slice ⟨t,hφ.1.1⟩ from
        SliceManifold.toSlice_comp_toSliceManifold ht φ hφ.1 hφ.2]
    exact comap_eq_withDensity_regularPartConjugateDensity (F := F) (Subset.rfl : I ⊆ I) hI
      (μ.restrict F Subset.rfl) hlater φ hφ.1 ht
  have hV : (V.withDensity ρ).comap j =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity (ρ ∘ j) := by
    ext A hA
    rw [hj.comap_apply,withDensity_apply _ (hj.measurableSet_image' hA),withDensity_apply _ hA]
    exact DifferentialGeometry.Geometry.Measure.setLIntegral_image_of_injective_local_isometry
      (φ.metric t) G j (φ.isLocalDiffeomorph_toSliceManifold hφ.1 hφ.2) hj.injective
      (fun x v w => (φ.inner_sliceMetric_toSliceManifold hφ.1 hφ.2 x v w).symm) A ρ
  exact ((hj.map_comap (ν.comap e)).symm.trans
    (congrArg (Measure.map j) (hν.trans hV.symm))).trans (hj.map_comap (V.withDensity ρ))

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- On an entirely regular strict-past slice the actual global Riemannian
realization carries the original pair's distinguished probability density. -/
theorem goodSliceRealization_distinguished_density {h : ℝ} (Q : MetricFlowPair.{u} (Iic h))
    (full : Q.times = Iic h) {t : ℝ} (ht : t < h) :
    let ι : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
    let F := Q.flow.restrict ι
    let hIn : (Iio h).Nontrivial :=
      ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩
    ∀ (p : F.Slice ⟨t,ht⟩) (hint : F.IsIntrinsicAt ⟨t,ht⟩)
      (hreg : ∀ x : F.Slice ⟨t,ht⟩, F.HasLocalDimension ⟨⟨t,ht⟩,x⟩ 4),
    let R := goodSliceRealization F ordConnected_Iio hIn ht 4 p hreg hint
    let τ : Q.times := ⟨t,ι ht⟩
    (Q.conjugate.probability τ : Measure (Q.flow.Slice τ)).comap R.identify =
      (riemannianVolumeMeasure (𝓡 4) R.model.M R.model.metric).withDensity
        (fun x => ENNReal.ofReal (distinguishedStrictPastDensity full ⟨⟨t,ht⟩,R.identify x⟩)) := by
  intro ι F hIn p hint hreg R τ
  let μ := Q.conjugate.restrict Q.flow ι
  have H := comap_toSlice_distinguished_density (F := F) ordConnected_Iio hIn
    (fun s hs => by obtain ⟨r,h₁,h₂⟩ := exists_between (show s < h from hs); exact ⟨r,h₂,h₁⟩) μ ht 4
  change (μ.probability ⟨t,ht⟩ : Measure (F.Slice ⟨t,ht⟩)).comap
      (SliceManifold.toSlice (F := F) (n := 4) ht) =
    (riemannianVolumeMeasure (𝓡 4) R.model.M R.model.metric).withDensity _
  rw [H]
  congr 1
  funext x
  exact congrArg (fun z : F.SpaceTime => ENNReal.ofReal (distinguishedStrictPastDensity full z))
    (SliceManifold.mk_toSlice (F := F) (n := 4) (t := t) ht x).symm

end RicciFlow.VolumeDichotomy
