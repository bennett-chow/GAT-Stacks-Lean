import IndexTheory.Index.SpinorQuadraticSmoothSection4
import IndexTheory.Index.HermitianSectionH3ClosedRange
import IndexTheory.Index.MetricTwoFormRange4

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.Spin4.QuadraticSmoothRange4
private theorem point_mem_of_eq {X : Type*} (S : Set X) {x y : X}
    (h : x = y) (hy : y ∈ S) : x ∈ S := h.symm ▸ hy

open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexTwoForm4 MetricTwoFormRange4 QuadraticSmoothSection4
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH3ClosedRange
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
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual smooth polarization belongs to the closed range in EVERY
admissible chart of the original metric two-form H3 carrier. -/
theorem polarized_mem_allChartRange
    (s t : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb (polarized C g q hm hq s t) ∈
      allChartRange (F := C6) (V := (complexCore C).Fiber)
        I g ρ a b ha hb imaginarySelfDual := by
  apply (mem_allChartRange I g ρ a b ha hb imaginarySelfDual _).mpr
  intro c d χ hc hd
  change ∀ᵐ x, chartL2 (F := C6) (V := (complexCore C).Fiber) I g c d
    χ.contMDiff hc hd (smoothEmbedding I _ (polarized C g q hm hq s t)) x ∈ imaginarySelfDual
  rw [chartL2_smoothEmbedding]
  have hcoord := nested_chart_identity C g q hm hq c d χ (fun _ => 1)
    hd (fun _ _ => rfl) s t
  filter_upwards [(chartCoordinates_memLp I c d χ.contMDiff hc hd
    (polarized C g q hm hq s t)).coeFn_toLp] with x hx
  change (smoothChartL2 I g c d χ.contMDiff hc hd
    (polarized C g q hm hq s t)) x ∈ imaginarySelfDual
  change ((chartCoordinates_memLp I c d χ.contMDiff hc hd
    (polarized C g q hm hq s t)).toLp _) x ∈ imaginarySelfDual
  rw [hx]
  rw [show chartCoordinatesLinear I c d χ (polarized C g q hm hq s t) x =
    QuadraticPolarization4.polarization
      (chartCoordinatesLinear I c d (fun _ => 1) s x)
      (chartCoordinatesLinear I c d χ t x) from congrFun hcoord x]
  exact polarization_mem _ _

/-- The range contains the exact original quadratic diagonal, with no supplied
range-membership hypothesis and no intrinsic Hodge identification. -/
theorem quadratic_mem_allChartRange
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb (quadratic C g q hm hq s) ∈
      allChartRange (F := C6) (V := (complexCore C).Fiber)
        I g ρ a b ha hb imaginarySelfDual := by
  have h := polarized_mem_allChartRange C g q hm hq ρ a b ha hb s s
  exact point_mem_of_eq
    (allChartRange (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb imaginarySelfDual : Set _)
    (congrArg (HermitianSectionH3.smoothEmbeddingH3 (F := C6)
      (V := (complexCore C).Fiber) I g ρ a b ha hb)
      (polarized_diagonal C g q hm hq s)).symm h

end IndexTheory.Index.Spin4.QuadraticSmoothRange4
