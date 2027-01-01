/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDensity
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
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] borelOf

/-- At any nonterminal interior chart time, pulling the distinguished probability to the
native smooth slice gives exactly the nonterminal density used in the potential. -/
theorem comap_toSlice_nonterminal_density {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (μ : F.ConjugateHeatFlow) {t : ℝ} (ht : t ∈ I) (beforeEnd : ¬ IsGreatest I t) (d : ℕ) :
    letI : SigmaCompactSpace (SliceManifold F t d) := SliceManifold.sigmaCompactSpace hI hIn
    (μ.probability ⟨t,ht⟩ : Measure (F.Slice ⟨t,ht⟩)).comap (SliceManifold.toSlice (n := d) ht) =
      (riemannianVolumeMeasure (𝓡 d) (SliceManifold F t d) (SliceManifold.metric F t d)).withDensity
        (fun x => ENNReal.ofReal
          (nonterminalDensity hI μ ((x : F.regularPart) : F.SpaceTime))) := by
  let : SigmaCompactSpace (SliceManifold F t d) := SliceManifold.sigmaCompactSpace hI hIn
  let : BorelSpace (SliceManifold F t d) := ⟨rfl⟩
  let e := SliceManifold.toSlice (F := F) (n := d) ht
  let ν := (μ.probability ⟨t,ht⟩ : Measure (F.Slice ⟨t,ht⟩))
  let G := SliceManifold.metric F t d
  let V := riemannianVolumeMeasure (𝓡 d) (SliceManifold F t d) G
  let ρ := fun x : SliceManifold F t d => ENNReal.ofReal
    (nonterminalDensity hI μ ((x : F.regularPart) : F.SpaceTime))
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
    exact comap_eq_withDensity_nonterminalDensity hI μ φ hφ.1 beforeEnd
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

end RicciFlow.VolumeDichotomy
