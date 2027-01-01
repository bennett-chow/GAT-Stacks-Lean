import IndexTheory.Index.MetricSelfDualProjection4
import IndexTheory.Index.HermitianSectionH3ClosedRange
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.MetricSelfDualSmoothProjection4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open MetricComplexTwoForm4 MetricTwoFormRange4 MetricSelfDualProjection4
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH3ClosedRange
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : Spin4.SpinCCocycle4 I M ι)

/-- The equivariant projection acts on the SAME smooth exterior bundle. -/
def projectSection (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) :
    ContMDiffSection I C6 ∞ (complexCore C).Fiber where
  toFun x := projection (s x)
  contMDiff_toFun := by
    intro x
    rw [contMDiffAt_section]
    have hs := s.contMDiff.contMDiffAt (x := x)
    rw [contMDiffAt_section] at hs
    apply (projection.contDiff.contMDiff.contMDiffAt.comp x hs).congr_of_eventuallyEq
    filter_upwards [(C.isOpen_baseSet (C.indexAt x)).mem_nhds (C.mem_baseSet_at x)] with y hy
    change action (C.transition (C.indexAt y) (C.indexAt x) y) (projection (s y)) =
      projection (action (C.transition (C.indexAt y) (C.indexAt x) y) (s y))
    exact (projection_action _ _).symm

theorem projectSection_apply (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber)
    (x : M) : projectSection C s x = projection (s x) := rfl

/-- Every containing genuine spin frame computes the same projection. -/
theorem projectSection_coordinates (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber)
    (i : ι) (x : M) (hx : x ∈ C.baseSet i) :
    ((complexCore C).localTriv i).linearMapAt ℂ x (projectSection C s x) =
      projection (((complexCore C).localTriv i).linearMapAt ℂ x (s x)) := by
  rw [((complexCore C).localTriv i).coe_linearMapAt_of_mem (R := ℂ) hx]
  exact (projection_action _ _).symm

def projectSectionLinear :
    ContMDiffSection I C6 ∞ (complexCore C).Fiber →ₗ[ℝ]
      ContMDiffSection I C6 ∞ (complexCore C).Fiber where
  toFun := projectSection C
  map_add' := by
    intro s t
    ext x
    exact projection.map_add (s x) (t x)
  map_smul' := by
    intro r s
    ext x
    exact projection.map_smul r (s x)

theorem projectSection_idempotent (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) :
    projectSection C (projectSection C s) = projectSection C s := by
  ext x
  exact projection_idempotent (s x)

/-- Whole zero-extended chart identity, with the original single output cutoff. -/
theorem projectSection_chart (c d : M) (χ : M → ℝ)
    (hd : tsupport χ ⊆ C.baseSet (C.indexAt d))
    (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) :
    chartCoordinatesLinear I c d χ (projectSection C s) =
      fun y => projection (chartCoordinatesLinear I c d χ s y) := by
  funext y
  by_cases hy : y ∈ chartTargetEuclid (I := I) c
  · change pushed I c (cutoffCoordinates I d χ (projectSection C s)) y =
      projection (pushed I c (cutoffCoordinates I d χ s) y)
    rw [pushed_apply_of_mem I c _ hy,pushed_apply_of_mem I c _ hy]
    change χ ((extChartAt I c).symm (toEuclidean.symm y)) • _ =
      projection (χ ((extChartAt I c).symm (toEuclidean.symm y)) • _)
    by_cases hx : (extChartAt I c).symm (toEuclidean.symm y) ∈ tsupport χ
    · have hp : (trivializationAt C6 (complexCore C).Fiber d).linearMapAt ℂ _
          (projectSection C s ((extChartAt I c).symm (toEuclidean.symm y))) =
          projection ((trivializationAt C6 (complexCore C).Fiber d).linearMapAt ℂ _
            (s ((extChartAt I c).symm (toEuclidean.symm y)))) :=
        projectSection_coordinates C s (C.indexAt d) _ (hd hx)
      rw [hp,map_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,zero_smul,map_zero]
  · rw [show chartCoordinatesLinear I c d χ (projectSection C s) y = 0 from
      pushed_apply_of_notMem I c _ hy,
      show chartCoordinatesLinear I c d χ s y = 0 from pushed_apply_of_notMem I c _ hy,
      map_zero]

section H3
variable [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The projection produces the exact original all-chart H3 range. -/
theorem projectSection_mem_allChartRange
    (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) :
    HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb (projectSection C s) ∈
      allChartRange (F := C6) (V := (complexCore C).Fiber)
        I g ρ a b ha hb imaginarySelfDual := by
  apply (mem_allChartRange I g ρ a b ha hb imaginarySelfDual _).mpr
  intro c d χ hc hd
  change ∀ᵐ x, chartL2 (F := C6) (V := (complexCore C).Fiber) I g c d
    χ.contMDiff hc hd (smoothEmbedding I _ (projectSection C s)) x ∈ imaginarySelfDual
  rw [chartL2_smoothEmbedding]
  filter_upwards [(chartCoordinates_memLp I c d χ.contMDiff hc hd
    (projectSection C s)).coeFn_toLp] with x hx
  change ((chartCoordinates_memLp I c d χ.contMDiff hc hd
    (projectSection C s)).toLp _) x ∈ imaginarySelfDual
  rw [hx,show chartCoordinatesLinear I c d χ (projectSection C s) x =
    projection (chartCoordinatesLinear I c d χ s x) from
      congrFun (projectSection_chart C c d χ hd s) x]
  exact projection_mem _
end H3
end IndexTheory.Index.MetricSelfDualSmoothProjection4
#lint- only unusedArguments simpNF synTaut
