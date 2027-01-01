import IndexTheory.Index.SpinorVariationH3Bound4
import IndexTheory.Index.SpinorReferenceGraphApproximation4
import IndexTheory.Index.CompactPerturbationFredholm
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.RoughH1DiracFamily4
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH3Real
open scoped Manifold ContDiff Topology
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open Spin4 Spin4.VariationUniform4 Spin4.VariationCompact4 Spin4.VariationWeitzenbock4
variable {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [SigmaCompactSpace M] [BoundarylessManifold I M]
open IndexTheory.Index.SpinorVariationH3Bound4
open HermitianSectionH1 Spin4.H1Dirac4 Spin4.BundleDiracComposition4
variable {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp⟩
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance positiveH1Complete : CompleteSpace
    (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :=
  HermitianSectionH1.h1Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd
private local instance negativeH1Complete : CompleteSpace
    (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :=
  HermitianSectionH1.h1Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd
/-- Actual original H1 operator for a coefficient in the literal original real H3.
It is the reference operator plus the uniquely completed normalized L2 variation. -/
def positiveH1Dirac (β : realH3Subspace Q ρ a b ha hb) :
    H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd →L[ℂ]
      NegativeL2Space C g :=
  Spin4.H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm
    (geometricForms_regularity g q hm hq) η c d hc hd +
      (positiveVariationH3 Q ρ a b ha hb q hm hq β).comp
        (inclusion I g η c d hc hd)

/-- Exact agreement with the original fixed-smooth geometric H1 operator. -/
theorem positiveH1Dirac_smooth_coefficient
    (β : SmoothRealOneForm (I := I) (M := M)) :
    positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd (realSmoothH3 Q ρ a b ha hb β) =
      Spin4.H1Dirac4.positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) η c d hc hd := by
  unfold positiveH1Dirac
  rw [positiveVariationH3_smooth]
  have h := positiveH1Dirac_difference g q hm hq β η c d hc hd
  exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp h).symm

/-- The actual completed coefficient perturbation factors through original compact H1→L2. -/
theorem isCompactOperator_positive_variation
    (β : realH3Subspace Q ρ a b ha hb) :
    IsCompactOperator ((positiveVariationH3 Q ρ a b ha hb q hm hq β).comp
      (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)) :=
  (HermitianSectionRellich.isCompactOperator_inclusion
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd).clm_comp
      (positiveVariationH3 Q ρ a b ha hb q hm hq β)

/-- Actual original H1 operator for a coefficient in the literal original real H3.
It is the reference operator plus the uniquely completed normalized L2 variation. -/
def negativeH1Dirac (β : realH3Subspace Q ρ a b ha hb) :
    H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd →L[ℂ]
      PositiveL2Space C g :=
  Spin4.H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq) g q hm
    (geometricForms_regularity g q hm hq) η c d hc hd +
      (negativeVariationH3 Q ρ a b ha hb q hm hq β).comp
        (inclusion I g η c d hc hd)

/-- Exact agreement with the original fixed-smooth geometric H1 operator. -/
theorem negativeH1Dirac_smooth_coefficient
    (β : SmoothRealOneForm (I := I) (M := M)) :
    negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd (realSmoothH3 Q ρ a b ha hb β) =
      Spin4.H1Dirac4.negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) η c d hc hd := by
  unfold negativeH1Dirac
  rw [negativeVariationH3_smooth]
  have h := negativeH1Dirac_difference g q hm hq β η c d hc hd
  exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp h).symm

/-- The actual completed coefficient perturbation factors through original compact H1→L2. -/
theorem isCompactOperator_negative_variation
    (β : realH3Subspace Q ρ a b ha hb) :
    IsCompactOperator ((negativeVariationH3 Q ρ a b ha hb q hm hq β).comp
      (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)) :=
  (HermitianSectionRellich.isCompactOperator_inclusion
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).clm_comp
      (negativeVariationH3 Q ρ a b ha hb q hm hq β)

/-- The actual original positive H1 operator is Fredholm for EVERY original real H3 coefficient.
No higher weak gain, H5 coefficient, or numerical index formula is assumed. -/
theorem positiveH1Dirac_isFredholm (β : realH3Subspace Q ρ a b ha hb) :
    ContinuousLinearMap.IsFredholm (positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β) := by
  apply isFredholm_add_compact
  · exact (Spin4.ReferenceGraphApproximation4.reference_fredholm_and_index
      (C := C) g q hm hq η c d hc hd).1
  · exact isCompactOperator_positive_variation Q ρ a b ha hb q hm hq η c d hc hd β

/-- The same genuine original complex Fredholm index across the completed coefficient family. -/
theorem positiveH1Dirac_same_index (β : realH3Subspace Q ρ a b ha hb) :
    (positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β).toLinearMap.index =
      (Spin4.H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) η c d hc hd).toLinearMap.index := by
  apply index_add_compact
  · exact (Spin4.ReferenceGraphApproximation4.reference_fredholm_and_index
      (C := C) g q hm hq η c d hc hd).1
  · exact isCompactOperator_positive_variation Q ρ a b ha hb q hm hq η c d hc hd β
end IndexTheory.Index.RoughH1DiracFamily4
