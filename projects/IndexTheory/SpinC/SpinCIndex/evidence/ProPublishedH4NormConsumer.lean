import SpinCIndex.evidence.ProPublishedH4EvaluationConsumer
import SpinCIndex.evidence.ProHermitianH4NormConsumer

/-! Original completed H4 norm identities for both spinor bundles.
These use the already constructed point evaluations and the unchanged L2
inclusions, without a smooth-representative assumption on the H4 input. -/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionL2
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProPublishedH4NormConsumer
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

private local instance volumeFinite : MeasureTheory.IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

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

/-- The squared pointwise norm on the original positive H4 space is
integrable and agrees exactly with the original L2 norm. -/
theorem actualPositiveH4_integral_norm
    (w : SpaceH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :
    MeasureTheory.Integrable (fun x => ‖actualPositiveEvaluationH4 g ρ a b ha hb x w‖ ^ 2)
        (riemannianVolumeMeasure I M g) ∧
      (∫ x, ‖actualPositiveEvaluationH4 g ρ a b ha hb x w‖ ^ 2
        ∂riemannianVolumeMeasure I M g) =
      ‖inclusionH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb w‖ ^ 2 := by
  exact ProHermitianH4NormConsumer.evaluationH4_integral_norm
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (by simp) w

#check @actualPositiveH4_integral_norm
#print axioms actualPositiveH4_integral_norm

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

/-- The squared pointwise norm on the original negative H4 space is
integrable and agrees exactly with the original L2 norm. -/
theorem actualNegativeH4_integral_norm
    (w : SpaceH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :
    MeasureTheory.Integrable (fun x => ‖actualNegativeEvaluationH4 g ρ a b ha hb x w‖ ^ 2)
        (riemannianVolumeMeasure I M g) ∧
      (∫ x, ‖actualNegativeEvaluationH4 g ρ a b ha hb x w‖ ^ 2
        ∂riemannianVolumeMeasure I M g) =
      ‖inclusionH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb w‖ ^ 2 := by
  exact ProHermitianH4NormConsumer.evaluationH4_integral_norm
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (by simp) w

#check @actualNegativeH4_integral_norm
#print axioms actualNegativeH4_integral_norm

end NegativeEvaluation

end IndexTheory.SpinCIndex.ProPublishedH4NormConsumer
