import IndexTheory.Index.MetricComplexTwoFormCore4
import IndexTheory.Index.SpinorQuadraticDescent4
import IndexTheory.Index.QuadraticPolarization4
import IndexTheory.Index.HermitianSectionChartL2
import IndexTheory.Index.HermitianSectionNestedCutoff

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
namespace IndexTheory.Index.Spin4.QuadraticSmoothSection4
open Bundle Set Filter DifferentialGeometry
open MetricComplexTwoForm4 QuadraticPolarization4 QuadraticDescent4
open HermitianSectionChartL2 DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

/-- The original quadratic section, in the actual Hermitian exterior C6 core. -/
def quadratic (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    ContMDiffSection I C6 ∞ (complexCore C).Fiber :=
  fromComplexForm C g q hm hq (quadraticSection C g q hm hq s)

/-- The normalized smooth polarization uses the original quadratic, not a new form. -/
def polarized (s t : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    ContMDiffSection I C6 ∞ (complexCore C).Fiber :=
  (1/2 : ℝ) • (quadratic C g q hm hq (s+t) - quadratic C g q hm hq s - quadratic C g q hm hq t)

/-- Every containing chart computes the actual normalized quadratic coefficients. -/
theorem quadratic_coordinates (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (i : ι) (x : M) (hx : x ∈ C.baseSet i) :
    ((complexCore C).localTriv i).linearMapAt ℂ x (quadratic C g q hm hq s x) =
      polarization ((C.positiveCore.localTriv i).linearMapAt ℂ x (s x))
        ((C.positiveCore.localTriv i).linearMapAt ℂ x (s x)) := by
  rw [((complexCore C).localTriv i).coe_linearMapAt_of_mem (R := ℂ) hx,
    (C.positiveCore.localTriv i).coe_linearMapAt_of_mem (R := ℂ) hx]
  change ((complexCore C).localTriv i ⟨x,fiberEquiv C g q x (bundleQuadratic C g q x (s x))⟩).2 = _
  rw [localTriv_fiberEquiv C g q hm i x hx,tangentCoordinatesEquiv_apply]
  ext p
  exact (congrFun (bundleQuadratic_coordinates C g q hm i x hx (s x)) p).trans
    (polarization_diagonal _ p).symm

private theorem polarization_cross (u v : positiveSpinors) :
    (1/2 : ℝ) • (polarization (u+v) (u+v) - polarization u u - polarization v v) =
      polarization u v := by
  simp only [map_add,add_apply]
  rw [polarization_symmetric v u]
  module

/-- Actual global polarization has the same local real-bilinear model in every chart. -/
theorem polarized_coordinates (s t : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (i : ι) (x : M) (hx : x ∈ C.baseSet i) :
    ((complexCore C).localTriv i).linearMapAt ℂ x (polarized C g q hm hq s t x) =
      polarization ((C.positiveCore.localTriv i).linearMapAt ℂ x (s x))
        ((C.positiveCore.localTriv i).linearMapAt ℂ x (t x)) := by
  let L := (((complexCore C).localTriv i).linearMapAt ℂ x).restrictScalars ℝ
  change L ((1/2 : ℝ) • (quadratic C g q hm hq (s+t) x - quadratic C g q hm hq s x - quadratic C g q hm hq t x)) = _
  rw [map_smul,map_sub,map_sub]
  dsimp only [L,LinearMap.restrictScalars_apply]
  rw [quadratic_coordinates C g q hm hq (s+t) i x hx,
    quadratic_coordinates C g q hm hq s i x hx,quadratic_coordinates C g q hm hq t i x hx]
  change (1/2 : ℝ) • (polarization (((C.positiveCore.localTriv i).linearMapAt ℂ x) (s x+t x)) (((C.positiveCore.localTriv i).linearMapAt ℂ x) (s x+t x)) - _ - _) = _
  rw [map_add]
  exact polarization_cross _ _

/-- The smooth diagonal is the original quadratic section, with its original normalization. -/
theorem polarized_diagonal (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    polarized C g q hm hq s s = quadratic C g q hm hq s := by
  ext x
  have h := polarized_coordinates C g q hm hq s s (C.indexAt x) x (C.mem_baseSet_at x)
  rw [← quadratic_coordinates C g q hm hq s (C.indexAt x) x (C.mem_baseSet_at x)] at h
  rw [((complexCore C).localTriv (C.indexAt x)).coe_linearMapAt_of_mem (R := ℂ) (C.mem_baseSet_at x)] at h
  have hs (v : (complexCore C).Fiber x) : ((complexCore C).localTriv (C.indexAt x) ⟨x,v⟩).2 = v :=
    (complexCore C).coordChange_self (C.indexAt x) x (C.mem_baseSet_at x) v
  exact (hs _).symm.trans (h.trans (hs _))

/-- In the selected fiber model the smooth polarization is the actual normalized B. -/
theorem polarized_apply (s t : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (x : M) : polarized C g q hm hq s t x = polarization (s x) (t x) := by
  have h := polarized_coordinates C g q hm hq s t (C.indexAt x) x (C.mem_baseSet_at x)
  rw [((complexCore C).localTriv (C.indexAt x)).coe_linearMapAt_of_mem (R := ℂ) (C.mem_baseSet_at x),
    (C.positiveCore.localTriv (C.indexAt x)).coe_linearMapAt_of_mem (R := ℂ) (C.mem_baseSet_at x)] at h
  have hp (v : C.positiveCore.Fiber x) : (C.positiveCore.localTriv (C.indexAt x) ⟨x,v⟩).2 = v :=
    C.positiveCore.coordChange_self (C.indexAt x) x (C.mem_baseSet_at x) v
  have ho (v : (complexCore C).Fiber x) : ((complexCore C).localTriv (C.indexAt x) ⟨x,v⟩).2 = v :=
    (complexCore C).coordChange_self (C.indexAt x) x (C.mem_baseSet_at x) v
  exact (ho _).symm.trans (h.trans (congrArg₂ (fun u v => polarization u v) (hp _) (hp _)))

/-- Genuine real bilinearity on the original smooth-section carriers. -/
def polarizedLinear :
    ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber →ₗ[ℝ]
      (ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber →ₗ[ℝ]
        ContMDiffSection I C6 ∞ (complexCore C).Fiber) where
  toFun s :=
    { toFun := polarized C g q hm hq s
      map_add' := by intro t u; ext x; simp only [polarized_apply,ContMDiffSection.coe_add,Pi.add_apply,map_add]
      map_smul' := by intro r t; ext x; simp only [polarized_apply,ContMDiffSection.coe_smul,Pi.smul_apply,map_smul,RingHom.id_apply] }
  map_add' := by
    intro s t
    apply LinearMap.ext
    intro u
    ext x
    change polarized C g q hm hq (s+t) u x = (polarized C g q hm hq s u + polarized C g q hm hq t u) x
    simp only [polarized_apply,ContMDiffSection.coe_add,Pi.add_apply,map_add,add_apply]
  map_smul' := by
    intro r s
    apply LinearMap.ext
    intro t
    ext x
    change polarized C g q hm hq (r • s) t x = (r • polarized C g q hm hq s t) x
    simp only [polarized_apply,ContMDiffSection.coe_smul,Pi.smul_apply,map_smul,smul_apply]

/-- ONE smaller cutoff multiplies the output; the first factor uses a nested cutoff.
This is equality of whole zero-extended functions, before any differentiation. -/
theorem nested_chart_identity (c d : M) (χ η : M → ℝ)
    (hd : tsupport χ ⊆ C.baseSet (C.indexAt d))
    (he : ∀ x ∈ tsupport χ, η x = 1)
    (s t : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    chartCoordinatesLinear I c d χ (polarized C g q hm hq s t) =
      fun y => polarization (chartCoordinatesLinear I c d η s y)
        (chartCoordinatesLinear I c d χ t y) := by
  funext y
  by_cases hy : y ∈ chartTargetEuclid (I := I) c
  · change pushed I c (cutoffCoordinates I d χ (polarized C g q hm hq s t)) y =
      polarization (pushed I c (cutoffCoordinates I d η s) y) (pushed I c (cutoffCoordinates I d χ t) y)
    rw [pushed_apply_of_mem I c _ hy,pushed_apply_of_mem I c _ hy,pushed_apply_of_mem I c _ hy]
    change χ ((extChartAt I c).symm (toEuclidean.symm y)) • _ =
      polarization (η ((extChartAt I c).symm (toEuclidean.symm y)) • _) (χ ((extChartAt I c).symm (toEuclidean.symm y)) • _)
    by_cases hx : (extChartAt I c).symm (toEuclidean.symm y) ∈ tsupport χ
    · have hp : (trivializationAt C6 (complexCore C).Fiber d).linearMapAt ℂ _
          (polarized C g q hm hq s t ((extChartAt I c).symm (toEuclidean.symm y))) =
          polarization ((trivializationAt positiveSpinors C.positiveCore.Fiber d).linearMapAt ℂ _ (s ((extChartAt I c).symm (toEuclidean.symm y))))
            ((trivializationAt positiveSpinors C.positiveCore.Fiber d).linearMapAt ℂ _ (t ((extChartAt I c).symm (toEuclidean.symm y)))) :=
        polarized_coordinates C g q hm hq s t (C.indexAt d) _ (hd hx)
      rw [hp,he _ hx,one_smul,map_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,zero_smul,map_zero]
  · have hz : chartCoordinatesLinear I c d χ (polarized C g q hm hq s t) y = 0 :=
      pushed_apply_of_notMem I c _ hy
    have ht : chartCoordinatesLinear I c d χ t y = 0 := pushed_apply_of_notMem I c _ hy
    rw [hz,ht,map_zero]

/-- The nested cutoff and the two-spinor whole-function identity are produced
from the actual compact chart support, before choosing either section. -/
theorem exists_nested_chart_identity [T2Space M] [CompactSpace M]
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) :
    ∃ η : C^∞⟮I, M; ℝ⟯,
      tsupport (η : M → ℝ) ⊆ (chartAt H c).source ∧
      tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d) ∧
      (∀ᶠ x in 𝓝ˢ (tsupport (χ : M → ℝ)), η x = 1) ∧
      (∀ x, η x ∈ Icc 0 1) ∧
      ∀ s t : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber,
        chartCoordinatesLinear I c d χ (polarized C g q hm hq s t) =
          fun y => polarization (chartCoordinatesLinear I c d η s y)
            (chartCoordinatesLinear I c d χ t y) := by
  obtain ⟨η,hη,_,hs,he,hr⟩ := NestedChartCutoff.exists_smooth_cutoff_of_compact_subset I
    (isClosed_tsupport (χ : M → ℝ)).isCompact
    ((chartAt H c).open_source.inter (C.isOpen_baseSet (C.indexAt d)))
    (subset_inter hc hd)
  refine ⟨⟨η,hη⟩,fun x hx => (hs hx).1,fun x hx => (hs hx).2,he,hr,?_⟩
  intro s t
  exact nested_chart_identity C g q hm hq c d χ η hd (fun x hx => he.self_of_nhdsSet x hx) s t

end IndexTheory.Index.Spin4.QuadraticSmoothSection4
