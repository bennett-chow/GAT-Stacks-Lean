/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.RegularRegion
import RicciFlow.CheegerNaber2015.CodimensionTwo.MetricAtlas.GlobalMetric

/-! Gluing the metric on the noncomplete regular region while retaining all its local distances. -/
noncomputable section
open Metric Manifold Set Filter WithLp IsManifold
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry
open DifferentialGeometry.Geometry Geometry.Curvature
variable {n : ℕ} {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The glued Ricci-flat metric on a possibly noncomplete region. Its restrictions are
exactly the model pullbacks and its distances agree locally with the given metric. -/
theorem exists_ricciFlat_metric_with_patches [NeZero (Module.finrank ℝ (Euc n))]
    (A : ∀ p : X, RiemannianModelChart n p)
    (hR : ∀ p z, z ∈ (A p).chart.target → ricciTensor (A p).modelMetric z = 0) :
    letI := riemannianModelChartedSpace A
    letI := riemannianModelChartedSpace_isManifold A
    ∃ g : SmoothRiemannianMetric (𝓡 n) X,
      (∀ x, g.restrictOpen (A x).domain = (A x).patchMetric (chart_mem_maximalAtlas x)) ∧
      (∀ x, ricciTensor g x = 0) ∧
      ∀ x : X, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, riemannianEDistOf g a b = edist a b := by
  let := riemannianModelChartedSpace A
  let := riemannianModelChartedSpace_isManifold A
  have hC (p : X) : (A p).chart ∈ maximalAtlas (𝓡 n) ∞ X := chart_mem_maximalAtlas p
  obtain ⟨g, hg, _⟩ := Geometry.Metric.exists_unique_metric_of_open_cover (fun p => (A p).domain)
    (fun p => (A p).patchMetric (hC p)) (fun x => ⟨x, (A x).mem_source⟩)
    (fun i j _ hi hj => (A i).patchMetric_agree (A j) (hC i) (hC j) hi hj)
  refine ⟨g, hg, fun p => ?_, fun p => ?_⟩
  · let C := A p
    let x : C.domain := ⟨p, C.mem_source⟩
    let : LocallyCompactSpace C.domain := C.domain.isOpen.locallyCompactSpace
    ext v w
    have H := ricciTensor_restrictOpen g C.domain x (v : Euc n) (w : Euc n)
    rw [hg p, mfderiv_subtype_val] at H
    have h := ricciTensor_localPullMetric C.modelMetric C.parameterMap
      (C.parameterMap_localDiffeomorph (hC p)) x v w
    have hzero : ricciTensor C.modelMetric (C.parameterMap x) = 0 :=
      hR p _ (C.chart.map_source x.property)
    rw [hzero] at h
    exact H.symm.trans h
  · let C := A p
    let x : C.domain := ⟨p, C.mem_source⟩
    obtain ⟨U, hU, he⟩ := C.exists_patchMetric_distance_eq (hC p) x
    obtain ⟨V, hV, hVd⟩ := Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq
      g C.domain x
    have hi := C.domain.isOpen.isOpenEmbedding_subtypeVal
    have hmem : Subtype.val '' U ∈ 𝓝 p := hi.map_nhds_eq x ▸ mem_map.mpr
      (mem_of_superset hU (subset_preimage_image _ _))
    refine ⟨(Subtype.val '' U) ∩ V, inter_mem hmem hV, ?_⟩
    rintro _ ⟨⟨a, ha, rfl⟩, hav⟩ _ ⟨⟨b, hb, rfl⟩, hbv⟩
    rw [← hVd a b hav hbv, hg p]
    exact he a ha b hb

end DifferentialGeometry
