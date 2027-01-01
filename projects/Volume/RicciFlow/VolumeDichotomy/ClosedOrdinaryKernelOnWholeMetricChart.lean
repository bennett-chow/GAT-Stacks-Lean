/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOrdinaryKernelOnMetricChartOverlap
import RicciFlow.VolumeDichotomy.ClosedZeroVolumeOfCubicDeletionOnMetricModel

/-! # The original later-pole measure on the entire prescribed metric model -/
noncomputable section
open Set Function Filter Metric MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] borelOf PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
private local instance {X : Type*} [TopologicalSpace X] (U : Opens X) :
    MeasurableSpace U := borel U
private local instance {X : Type*} [TopologicalSpace X] (U : Opens X) : BorelSpace U := ⟨rfl⟩

/-- A full native regular slice for the pole law and cubic tubes for its deletion
identify the original kernel on every measurable subset of this metric chart. -/
theorem metric_model_ordinary_kernel_eq_density_on_whole_chart
    {I : Set ℝ} (F : MetricFlow.{u} I) (ord : I.OrdConnected) (non : I.Nontrivial)
    (past : ∀ t ∈ I, ∃ s ∈ I, s < t) (t : I) [Nonempty (SliceManifold F t 4)]
    (pole : F.SpaceTime) (before : (t : ℝ) < pole.time)
    (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → F.Slice t)
    (hj : Topology.IsOpenEmbedding j) (distances : ∀ p : M.M, ∃ B ∈ 𝓝 p,
      ∀ y ∈ B, ∀ z ∈ B, edist (j y) (j z) = riemannianEDistOf M.metric y z) :
    let e := SliceManifold.toSlice (F := F) (n := 4) t.2
    let bad := (range e)ᶜ
    let μ := F.kernel t pole.time before.le pole.point
    μ bad = 0 → ∀ o : F.Slice t,
    (∀ (k : ℕ) (U : Set (F.Slice t)) (f : F.Slice t → EuclideanSpace ℝ (Fin 4)) (L : ℝ≥0),
      LipschitzOnWith L f U → ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r, 0 < r → r < δ →
        volume (thickening r (f '' ((closedBall o (k : ℝ) ∩ bad) ∩ U))) < ⊤ ∧
        volume.real (thickening r (f '' ((closedBall o (k : ℝ) ∩ bad) ∩ U))) ≤ C * r ^ 3) →
    μ.comap j = (riemannianVolumeMeasure (𝓡 4) M.M M.metric).withDensity
      (fun x => ENNReal.ofReal (F.regularPartHeatKernel pole ⟨t,j x⟩)) := by
  intro e bad μ noMass o tubes
  let : BorelSpace M.M := ⟨rfl⟩
  let emb := SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := F) t.2 (by decide : 4 ≠ 0)
  let U : Opens M.M := ⟨j ⁻¹' range e,emb.isOpen_range.preimage hj.continuous⟩
  let : SigmaCompactSpace U :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen (𝓡 4) U.isOpen)
  let gVol := riemannianVolumeMeasure (𝓡 4) M.M M.metric
  let v (x : M.M) := ENNReal.ofReal (F.regularPartHeatKernel pole ⟨t,j x⟩)
  let ι := (Subtype.val : U → M.M)
  have mi : MeasurableEmbedding ι :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel U)
  have mj := hj.measurableEmbedding
  have kernelNull : (μ.comap j) (U : Set M.M)ᶜ = 0 := by
    rw [mj.comap_apply]
    exact measure_mono_null (by rintro _ ⟨x,hx,rfl⟩; exact hx) noMass
  have volumeNull : gVol (U : Set M.M)ᶜ = 0 :=
    metric_model_volume_zero_of_cubic_spatial_deletion o bad emb.isOpen_range.isClosed_compl
      tubes M j hj distances
  have densityNull := withDensity_absolutelyContinuous gVol v volumeNull
  have first : (μ.comap j).comap ι = μ.comap (j ∘ ι) := by
    ext A
    rw [mi.comap_apply,mj.comap_apply,(mj.comp mi).comap_apply,Set.image_comp]
  have onOpen := metric_model_ordinary_kernel_on_native_overlap F ord non past t
    (by decide : 0 < 4) pole before M j hj distances
  have restricted := comap_chart_density_on_open M.metric U (gVol.withDensity v)
    (φ := id) MeasurableEmbedding.id v (Measure.comap_id _)
  have equalOnOpen : (μ.comap j).comap ι = (gVol.withDensity v).comap ι :=
    first.trans (onOpen.trans restricted.symm)
  have extend := congrArg (Measure.map ι) equalOnOpen
  rw [mi.map_comap,mi.map_comap,show range ι = (U : Set M.M) from Subtype.range_coe,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr kernelNull),
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr densityNull)] at extend
  exact extend

end RicciFlow.VolumeDichotomy
