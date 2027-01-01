/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeMetricProduct
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeTopology

/-! # The actual native chart supplies its full spacetime metric

Joint smoothness is proved from the original chart's Ricci flow. The metric
keeps that same time-dependent family at every physical time.
-/
noncomputable section
open Set Bundle DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.SpacetimeChart
universe u
variable {I : Set ℝ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}

/-- The original chart's metric is genuinely jointly smooth on its open
physical product domain; no additional joint-smoothness input is required. -/
theorem characteristic_metric_joint (φ : SpacetimeChart I X time) :
    ContMDiff (𝓘(ℝ).prod (𝓡 φ.dim))
      ((𝓡 φ.dim).prod 𝓘(ℝ,
        EuclideanSpace ℝ (Fin φ.dim) →L[ℝ] EuclideanSpace ℝ (Fin φ.dim) →L[ℝ] ℝ)) ∞
      (fun p : φ.interiorTimeDomain × φ.Carrier =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin φ.dim) →L[ℝ]
          EuclideanSpace ℝ (Fin φ.dim) →L[ℝ] ℝ)
          (E := fun x : φ.Carrier =>
            TangentSpace (𝓡 φ.dim) x →L[ℝ] TangentSpace (𝓡 φ.dim) x →L[ℝ] ℝ)
          p.2 ((φ.metric p.1).inner p.2)) := by
  have joint := contMDiffOn_of_forall_metricFamilySmoothOn (g := φ.metric)
    isOpen_interior (fun c d hcd within =>
      (φ.isRicciFlowOn.locallySmooth c (interior_subset (within (left_mem_Icc.mpr hcd.le)))
        d (interior_subset (within (right_mem_Icc.mpr hcd.le))) hcd.le).metricFamilySmoothOn hcd.le)
  have inclusion : ContMDiff (𝓘(ℝ).prod (𝓡 φ.dim)) (𝓘(ℝ).prod (𝓡 φ.dim)) ∞
      (fun p : φ.interiorTimeDomain × φ.Carrier => ((p.1 : ℝ), p.2)) :=
    ((contMDiff_subtype_val (I := 𝓘(ℝ)) (U := φ.interiorTimeDomain)).comp
      contMDiff_fst).prodMk contMDiff_snd
  exact joint.comp_contMDiff inclusion (fun p => ⟨p.1.2, mem_univ _⟩)

/-- The native product chart carries its literal `q dt² + g_t` full metric. -/
def characteristicProductMetric (φ : SpacetimeChart I X time) (q : ℝ) (positive : 0 < q) :
    SmoothRiemannianMetric (𝓘(ℝ).prod (𝓡 φ.dim))
      (φ.interiorTimeDomain × φ.Carrier) :=
  RicciFlow.VolumeDichotomy.characteristicTimeSliceMetric
    φ.interiorTimeDomain q positive φ.metric φ.characteristic_metric_joint

/-- No spatial metric, physical clock, or point has been changed. -/
theorem characteristicProductMetric_inner (φ : SpacetimeChart I X time)
    (q : ℝ) (positive : 0 < q) (p : φ.interiorTimeDomain × φ.Carrier)
    (v w : TangentSpace (𝓘(ℝ).prod (𝓡 φ.dim)) p) :
    (φ.characteristicProductMetric q positive).inner p v w =
      q * v.1 * w.1 + (φ.metric p.1).inner p.2 v.2 w.2 :=
  RicciFlow.VolumeDichotomy.characteristicTimeSliceMetric_inner
    φ.interiorTimeDomain q positive φ.metric φ.characteristic_metric_joint p v w

end RicciFlow.Geometry.SpacetimeChart
