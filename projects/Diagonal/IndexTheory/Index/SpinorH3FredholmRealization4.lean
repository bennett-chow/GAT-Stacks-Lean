import IndexTheory.Index.SpinorH3Realization4
import IndexTheory.Index.SpinorH3InhomogeneousRegularity4
import IndexTheory.Index.SpinorReferenceGraphApproximation4
import IndexTheory.Index.FredholmRealizationComparison

noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.H3FredholmRealization4
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionH2 WeakDirac4 H1Dirac4 H3Dirac4
open BundleDiracComposition4 VariationWeitzenbock4 H3Realization4 H3InhomogeneousRegularity4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} (C : SpinCCocycle4 I M ι)
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (R : SpinCFrameRegularity4 A g q) [SigmaCompactSpace M] [BoundarylessManifold I M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Direct comparison with the original H1 map proves actual positive H3
Fredholmness and preserves the same reference complex analytic index.
The H2 Fredholm theorem is not a premise. -/
theorem reference_H3_fredholm_and_index :
    let D3 := positiveH3Dirac C (geometricForms g q hm hq) g q hm hq (geometricForms_regularity g q hm hq) ρ a b ha hb
    let Dref := positiveH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) ρ a b ha hb
    D3.IsFredholm ∧ D3.toLinearMap.index = Dref.toLinearMap.index := by
  let A0 := geometricForms g q hm hq
  let R0 := geometricForms_regularity g q hm hq
  let D3 := positiveH3Dirac C A0 g q hm hq R0 ρ a b ha hb
  let D1 := positiveH1Dirac C A0 g q hm R0 ρ a b ha hb
  let jE := HermitianSectionH3.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  let jF := HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  let : CompleteSpace (HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
    HermitianSectionH3.h3Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  let : CompleteSpace (H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
    HermitianSectionH2.h2Complete I g ρ a b ha hb
  have hc : ∀ v, D1 (jE v) = jF (D3 v) :=
    fun v => (positiveH3Dirac_inclusion C A0 g q hm hq R0 ρ a b ha hb v).symm
  have hreg : ∀ u f, D1 u = jF f → u ∈ jE.range :=
    positive_reference_inhomogeneous_regularity C g q hm hq ρ a b ha hb
  have hbase := ReferenceGraphApproximation4.reference_fredholm_and_index (C := C) g q hm hq ρ a b ha hb
  have hD1 : D1.IsFredholm := hbase.1
  have hjE : Function.Injective jE := HermitianSectionH3.toH1_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  have hjF : Function.Injective jF := HermitianSectionH2.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  have hdense : DenseRange jF := HermitianSectionH2.denseRange_inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  have hi := RealizationComparison.index_eq D3 D1 jE jF hc hjE hjF hreg hD1 hdense
  exact ⟨RealizationComparison.isFredholm D3 D1 jE jF hc hjE hjF hreg hD1 hdense,
    hi⟩

/-- Direct comparison with the original H1 map proves actual positive H3
Fredholmness and preserves the same reference complex analytic index.
The H2 Fredholm theorem is not a premise. -/
theorem perturbed_H3_fredholm_and_index
    (β : SmoothRealOneForm (I := I) (M := M)) :
    let D3 := positiveH3Dirac C (perturbedGeometricForms g q hm hq β) g q hm hq (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb
    let Dref := positiveH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) ρ a b ha hb
    D3.IsFredholm ∧ D3.toLinearMap.index = Dref.toLinearMap.index := by
  let A0 := perturbedGeometricForms g q hm hq β
  let R0 := perturbedGeometricForms_regularity g q hm hq β
  let D3 := positiveH3Dirac C A0 g q hm hq R0 ρ a b ha hb
  let D1 := positiveH1Dirac C A0 g q hm R0 ρ a b ha hb
  let jE := HermitianSectionH3.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  let jF := HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  let : CompleteSpace (HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
    HermitianSectionH3.h3Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  let : CompleteSpace (H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
    HermitianSectionH2.h2Complete I g ρ a b ha hb
  have hc : ∀ v, D1 (jE v) = jF (D3 v) :=
    fun v => (positiveH3Dirac_inclusion C A0 g q hm hq R0 ρ a b ha hb v).symm
  have hreg : ∀ u f, D1 u = jF f → u ∈ jE.range :=
    positive_perturbed_inhomogeneous_regularity C g q hm hq ρ a b ha hb β
  have hbase := ReferenceGraphApproximation4.all_smooth_variations_fredholm_same_index (C := C) g q hm hq ρ a b ha hb β
  have hD1 : D1.IsFredholm := hbase.1
  have hjE : Function.Injective jE := HermitianSectionH3.toH1_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  have hjF : Function.Injective jF := HermitianSectionH2.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  have hdense : DenseRange jF := HermitianSectionH2.denseRange_inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  have hi := RealizationComparison.index_eq D3 D1 jE jF hc hjE hjF hreg hD1 hdense
  exact ⟨RealizationComparison.isFredholm D3 D1 jE jF hc hjE hjF hreg hD1 hdense,
    hi.trans hbase.2⟩

end IndexTheory.Index.Spin4.H3FredholmRealization4
