import IndexTheory.Index.SpinCBundleDiracSmooth4
import SpinCIndex.evidence.ProHermitianH4EvaluationConsumer

/-! Faithful original H⁴ point evaluation on both spinor bundles. These are
actual Sobolev evaluation maps with uniform bounds and exact smooth values.
The separate square-resolvent factorization is deliberately not asserted. -/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionL2
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProPublishedH4EvaluationConsumer
open ProHermitianSobolevAliasesConsumer

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ k, tsupport (ρ k) ⊆ (chartAt H (a k)).source)
  (hb : ∀ k, tsupport (ρ k) ⊆ C.baseSet (C.indexAt (b k)))

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section PositiveEvaluation

private local instance : NormedAddCommGroup
    (SpaceH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  ProHermitianSobolevAliasesConsumer.groupH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
private local instance : NormedSpace ℂ
    (SpaceH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  ProHermitianSobolevAliasesConsumer.normedH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb

private local instance : ∀ x, FiniteDimensional ℂ (C.positiveCore.Fiber x) :=
  fun x => VectorBundle.finiteDimensional ℂ positiveSpinors C.positiveCore.Fiber x
private local instance : ∀ x, CompleteSpace (C.positiveCore.Fiber x) :=
  fun x => FiniteDimensional.complete ℂ (C.positiveCore.Fiber x)

/-- Bounded point evaluation on the original positive H4 spinor space. -/
def actualPositiveEvaluationH4 (x : M) :
    SpaceH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      C.positiveCore.Fiber x :=
  ProHermitianH4EvaluationConsumer.evaluationH4
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb x

/-- Exact agreement with the original smooth positive section values. -/
theorem actualPositiveEvaluationH4_smooth (s : PositiveSmoothL2 C g) (x : M) :
    actualPositiveEvaluationH4 g ρ a b ha hb x
      (smoothLiftH4
        (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) =
      toSection I (riemannianVolumeMeasure I M g) s x := by
  exact ProHermitianH4EvaluationConsumer.evaluationH4_smooth
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (by simp) s x

/-- One bound precedes every base point on the original positive bundle. -/
theorem actualPositiveEvaluationH4_uniform :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖actualPositiveEvaluationH4 g ρ a b ha hb x‖ ≤ K := by
  exact ProHermitianH4EvaluationConsumer.evaluationH4_uniform
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (by simp)

/-- The unchanged positive inclusion is faithful and takes the actual H4
smooth lift to the original smooth-to-L2 embedding. -/
theorem actualPositiveH4_faithful :
    Function.Injective (inclusionH4
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) ∧
    ∀ s : PositiveSmoothL2 C g,
      inclusionH4
        (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (smoothLiftH4
          (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) =
      positiveSmoothEmbedding C g s := by
  exact ⟨inclusionH4_injective
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
    inclusionH4_smooth
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb⟩

#check @actualPositiveEvaluationH4
#print axioms actualPositiveEvaluationH4
#check @actualPositiveEvaluationH4_smooth
#print axioms actualPositiveEvaluationH4_smooth
#check @actualPositiveEvaluationH4_uniform
#print axioms actualPositiveEvaluationH4_uniform
#check @actualPositiveH4_faithful
#print axioms actualPositiveH4_faithful
#print actualPositiveEvaluationH4

end PositiveEvaluation

section NegativeEvaluation

private local instance : NormedAddCommGroup
    (SpaceH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  ProHermitianSobolevAliasesConsumer.groupH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
private local instance : NormedSpace ℂ
    (SpaceH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  ProHermitianSobolevAliasesConsumer.normedH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb

private local instance : ∀ x, FiniteDimensional ℂ (C.negativeCore.Fiber x) :=
  fun x => VectorBundle.finiteDimensional ℂ negativeSpinors C.negativeCore.Fiber x
private local instance : ∀ x, CompleteSpace (C.negativeCore.Fiber x) :=
  fun x => FiniteDimensional.complete ℂ (C.negativeCore.Fiber x)

/-- Bounded point evaluation on the original negative H4 spinor space. -/
def actualNegativeEvaluationH4 (x : M) :
    SpaceH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      C.negativeCore.Fiber x :=
  ProHermitianH4EvaluationConsumer.evaluationH4
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb x

/-- Exact agreement with the original smooth negative section values. -/
theorem actualNegativeEvaluationH4_smooth (s : NegativeSmoothL2 C g) (x : M) :
    actualNegativeEvaluationH4 g ρ a b ha hb x
      (smoothLiftH4
        (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) =
      toSection I (riemannianVolumeMeasure I M g) s x := by
  exact ProHermitianH4EvaluationConsumer.evaluationH4_smooth
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (by simp) s x

/-- One bound precedes every base point on the original negative bundle. -/
theorem actualNegativeEvaluationH4_uniform :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖actualNegativeEvaluationH4 g ρ a b ha hb x‖ ≤ K := by
  exact ProHermitianH4EvaluationConsumer.evaluationH4_uniform
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (by simp)

/-- The unchanged negative inclusion is faithful and takes the actual H4
smooth lift to the original smooth-to-L2 embedding. -/
theorem actualNegativeH4_faithful :
    Function.Injective (inclusionH4
      (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) ∧
    ∀ s : NegativeSmoothL2 C g,
      inclusionH4
        (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (smoothLiftH4
          (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) =
      negativeSmoothEmbedding C g s := by
  exact ⟨inclusionH4_injective
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
    inclusionH4_smooth
      (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb⟩

#check @actualNegativeEvaluationH4
#print axioms actualNegativeEvaluationH4
#check @actualNegativeEvaluationH4_smooth
#print axioms actualNegativeEvaluationH4_smooth
#check @actualNegativeEvaluationH4_uniform
#print axioms actualNegativeEvaluationH4_uniform
#check @actualNegativeH4_faithful
#print axioms actualNegativeH4_faithful
#print actualNegativeEvaluationH4

end NegativeEvaluation

end IndexTheory.SpinCIndex.ProPublishedH4EvaluationConsumer
