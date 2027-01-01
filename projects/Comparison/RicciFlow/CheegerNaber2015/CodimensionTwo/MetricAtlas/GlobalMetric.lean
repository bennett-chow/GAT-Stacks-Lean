import RicciFlow.CheegerNaber2015.CodimensionTwo.MetricAtlas.PatchDistance
import DifferentialGeometry.Geometry.Metric.ChartGluing

/-! The unique global smooth metric determined by an atlas of exact Riemannian model charts. -/
noncomputable section
open Set Manifold Metric Filter IsManifold
open scoped Manifold Topology ContDiff
namespace DifferentialGeometry
open DifferentialGeometry.Geometry Geometry.Curvature
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {Z : Type*} [MetricSpace Z]
  [NeZero (Module.finrank ℝ (Euc n))]

omit [NeZero (Module.finrank ℝ (Euc n))] in
private theorem exists_nhds_distance_eq_of_restrict
    [ChartedSpace (Euc n) Z] [IsManifold (𝓡 n) ∞ Z] (g : SmoothRiemannianMetric (𝓡 n) Z)
    (U : TopologicalSpace.Opens Z) (p : U)
    (hU : ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ V,
      riemannianEDistOf (g.restrictOpen U) x y = edist (x : Z) (y : Z)) :
    ∃ W ∈ 𝓝 (p : Z), ∀ x ∈ W, ∀ y ∈ W, riemannianEDistOf g x y = edist x y := by
  obtain ⟨V, hV, hVe⟩ := hU
  obtain ⟨T, hT, he⟩ := Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq g U p
  have hfilter : 𝓝 p = comap (Subtype.val : U → Z) (𝓝 (p : Z)) :=
    nhds_subtype (U : Set Z) p
  have hVc : V ∈ comap (Subtype.val : U → Z) (𝓝 (p : Z)) :=
    (congrArg (fun F : Filter U => V ∈ F) hfilter).mp hV
  obtain ⟨S, hS, hSV⟩ := mem_comap.mp hVc
  refine ⟨(S ∩ T) ∩ U, inter_mem (inter_mem hS hT) (U.isOpen.mem_nhds p.property), ?_⟩
  rintro x ⟨⟨hxS, hxT⟩, hxU⟩ y ⟨⟨hyS, hyT⟩, hyU⟩
  exact (he ⟨x, hxU⟩ ⟨y, hyU⟩ hxT hyT).symm.trans
    (hVe ⟨x, hxU⟩ (hSV hxS) ⟨y, hyU⟩ (hSV hyS))

/-- All local model metrics glue on the original topological space. If the local model is
Ricci-flat on each chart target, the resulting smooth global metric is Ricci-flat and
recovers the original metric-space distances locally at every point. -/
theorem exists_ricciFlat_metric_of_model_charts [ProperSpace Z]
    (A : ∀ p : Z, RiemannianModelChart n p)
    (hR : ∀ p z, z ∈ (A p).chart.target → ricciTensor (A p).modelMetric z = 0) :
    letI := riemannianModelChartedSpace A
    letI := riemannianModelChartedSpace_isManifold A
    ∃ g : SmoothRiemannianMetric (𝓡 n) Z, (∀ z, ricciTensor g z = 0) ∧
      ∀ z : Z, ∃ U ∈ 𝓝 z, ∀ x ∈ U, ∀ y ∈ U, riemannianEDistOf g x y = edist x y := by
  let := riemannianModelChartedSpace A
  let := riemannianModelChartedSpace_isManifold A
  have hC (p : Z) : (A p).chart ∈ maximalAtlas (𝓡 n) ∞ Z := chart_mem_maximalAtlas p
  let P (p : Z) := (A p).patchMetric (hC p)
  obtain ⟨g, hg, _⟩ := Geometry.Metric.exists_unique_metric_of_open_cover
    (fun p => (A p).domain) P (fun x => ⟨x, (A x).mem_source⟩)
    (fun i j _ hi hj => (A i).patchMetric_agree (A j) (hC i) (hC j) hi hj)
  refine ⟨g, fun z => ?_, fun z => ?_⟩
  · let C := A z
    let x : C.domain := ⟨z, C.mem_source⟩
    have hRic := C.patchMetric_ricci_eq_zero (hC z) (hR z) x
    ext v w
    have heq := ricciTensor_restrictOpen g C.domain x (v : Euc n) (w : Euc n)
    rw [hg z, mfderiv_subtype_val] at heq
    exact heq.symm.trans (DFunLike.congr_fun (DFunLike.congr_fun hRic v) w)
  · let C := A z
    let x : C.domain := ⟨z, C.mem_source⟩
    apply exists_nhds_distance_eq_of_restrict g C.domain x
    rw [hg z]
    exact C.exists_patchMetric_distance_eq (hC z) x

end DifferentialGeometry
