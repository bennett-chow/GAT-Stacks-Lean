import SpinCIndex.evidence.ProPublishedH4EvaluationConsumer
import SpinCIndex.evidence.ProHermitianH4ContinuityConsumer

/-! The actual H4 evaluations of both spinor bundles give continuous sections
in their original total-space topology. -/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionL2
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProPublishedH4ContinuityConsumer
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

open ProPublishedH4EvaluationConsumer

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

/-- Every original positive H4 evaluation section is continuous. -/
theorem actualPositiveH4_continuous
    (w : SpaceH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :
    Continuous (fun x => TotalSpace.mk' positiveSpinors x
      (actualPositiveEvaluationH4 g ρ a b ha hb x w)) := by
  exact ProHermitianH4ContinuityConsumer.evaluationH4_continuous
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (by simp) w

#check @actualPositiveH4_continuous
#print axioms actualPositiveH4_continuous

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

/-- Every original negative H4 evaluation section is continuous. -/
theorem actualNegativeH4_continuous
    (w : SpaceH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :
    Continuous (fun x => TotalSpace.mk' negativeSpinors x
      (actualNegativeEvaluationH4 g ρ a b ha hb x w)) := by
  exact ProHermitianH4ContinuityConsumer.evaluationH4_continuous
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (by simp) w

#check @actualNegativeH4_continuous
#print axioms actualNegativeH4_continuous

end NegativeEvaluation

end IndexTheory.SpinCIndex.ProPublishedH4ContinuityConsumer
