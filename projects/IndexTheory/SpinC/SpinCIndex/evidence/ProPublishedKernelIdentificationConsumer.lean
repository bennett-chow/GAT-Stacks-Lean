import SpinCIndex.evidence.ProPublishedFiniteKernelConsumer
import SpinCIndex.evidence.ProCompletedKernelConsumer
import SpinCIndex.evidence.ProPublishedH4SpacesConsumer

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProPublishedKernelIdentificationConsumer

open ProCompletedKernelConsumer ProCompletedSpectralModesConsumer
private theorem kernel_eq_completed
    {κ X H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {B : X → Type*} [∀ x, NormedAddCommGroup (B x)] [∀ x, InnerProductSpace ℂ (B x)]
    (b : HilbertBasis κ ℂ H) (rate : κ → ℝ) (Q : H →L[ℂ] G)
    (ev : ∀ x, G →L[ℂ] B x) (t : ℝ) (x y : X) :
    spectralSectionKernel (fun j x => ev x (Q ((((rate j + 1)^2 : ℝ) : ℂ) • b j))) rate t x y =
    completedSpectralKernel b rate Q 2 ev t x y := by
  simp only [completedSpectralKernel, completedSpectralMode, map_smul]

section Geometry

private local instance cached0 : NormedAddCommGroup positiveSpinors := inferInstance
private local instance cached1 : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance cached2 : NormedSpace ℝ positiveSpinors := inferInstance
private local instance cached3 : NormedAddCommGroup negativeSpinors := inferInstance
private local instance cached4 : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance cached5 : NormedSpace ℝ negativeSpinors := inferInstance

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ k, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q k y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet k))
  (β : SmoothRealOneForm (I := I) (M := M))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ k, tsupport (ρ k) ⊆ (chartAt H (a k)).source)
  (hb : ∀ k, tsupport (ρ k) ⊆ C.baseSet (C.indexAt (b k)))

private local instance cached6 : MeasurableSpace M := borel M
private local instance cached7 : BorelSpace M := ⟨rfl⟩

private local instance cached8 : NormedAddCommGroup (PositiveSmoothL2 C g) := inferInstance
private local instance cached9 : InnerProductSpace ℂ (PositiveSmoothL2 C g) := inferInstance
private local instance cached10 : NormedAddCommGroup (NegativeSmoothL2 C g) := inferInstance
private local instance cached11 : InnerProductSpace ℂ (NegativeSmoothL2 C g) := inferInstance

private local instance cached12 : NormedAddCommGroup (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance cached13 : InnerProductSpace ℂ (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance cached14 : NormedSpace ℂ (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance cached15 : NormedAddCommGroup (PositiveL2Space C g) := inferInstance
private local instance cached16 : InnerProductSpace ℂ (PositiveL2Space C g) := inferInstance
private local instance cached17 : NormedAddCommGroup (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance cached18 : InnerProductSpace ℂ (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance cached19 : NormedSpace ℂ (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance cached20 : NormedAddCommGroup (NegativeL2Space C g) := inferInstance
private local instance cached21 : InnerProductSpace ℂ (NegativeL2Space C g) := inferInstance

private local instance cached22 : CompleteSpace (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
private local instance cached23 : CompleteSpace (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb

private local instance cached24 : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩

open IndexTheory.SpinCIndex.ProPublishedH1CoreConsumer
open IndexTheory.SpinCIndex.ProPeetreEnergyConsumer

open IndexTheory.SpinCIndex.ProPublishedH1HeatConsumer
open WeakDirac4

open IndexTheory.SpinCIndex.ProPublishedH1ResolventConsumer

open ProHermitianSobolevAliasesConsumer
open ProPublishedEnergySpacesConsumer

open ProPublishedSobolevResolventConsumer ProPublishedEnergySpectrumConsumer
open ProPublishedH4EvaluationConsumer ProPublishedH4NormConsumer
open DifferentialGeometry.Integral.Measure

private local instance : MeasureTheory.IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

open ProHermitianH4KernelConsumer ProPublishedH4LiftConsumer ProPublishedH4HeatLiftConsumer
open ProPublishedH4SpacesConsumer

section Positive

private local instance : ∀ x, FiniteDimensional ℂ (C.positiveCore.Fiber x) :=
  fun x => VectorBundle.finiteDimensional ℂ positiveSpinors C.positiveCore.Fiber x
private local instance : ∀ x, CompleteSpace (C.positiveCore.Fiber x) :=
  fun x => FiniteDimensional.complete ℂ (C.positiveCore.Fiber x)

local notation "inc" => positiveInclusion g ρ a b ha hb
local notation "D" => positiveDirac g q hm hq β ρ a b ha hb
local notation "hc" => positiveCoercive g q hm hq β ρ a b ha hb

open ProPublishedFiniteKernelConsumer ProCompletedKernelConsumer ProCompletedSpectralModesConsumer
/-- The actual kernel is exactly the completed-mode kernel on the same
original H4 lift and evaluation; this identity asserts no extra smoothness. -/
theorem actualPositiveFiniteKernel_eq_completed (t : ℝ) (x y : M) :
    actualPositiveFiniteKernel (C := C) g q hm hq β ρ a b ha hb t x y =
    completedSpectralKernel
      (actualPositiveEigenbasis (C := C) g q hm hq β ρ a b ha hb)
      (energyEigenrate inc D hc)
      (positiveH4ResolventLift (C := C) g q hm hq β ρ a b ha hb) 2
      (positiveH4Evaluation (C := C) g ρ a b ha hb) t x y := by
  -- Apply the scalar-linearity lemma to the already typed right-hand kernel.
  -- This constructs an ordinary proof term; the kernel checks all alias conversions.
  run_tac Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let rhs := (← goal.getType).getAppArgs[2]!
    let args := rhs.getAppArgs
    let proof := Lean.mkAppN (Lean.mkConst ``kernel_eq_completed rhs.getAppFn.constLevels!)
      ((args.extract 0 (args.size - 5)) ++ args.extract (args.size - 4) args.size)
    goal.assign proof
    Lean.Elab.Tactic.replaceMainGoal []
#check @actualPositiveFiniteKernel_eq_completed
#print axioms actualPositiveFiniteKernel_eq_completed
#print actualPositiveFiniteKernel_eq_completed

end Positive

section Negative

private local instance : ∀ x, FiniteDimensional ℂ (C.negativeCore.Fiber x) :=
  fun x => VectorBundle.finiteDimensional ℂ negativeSpinors C.negativeCore.Fiber x
private local instance : ∀ x, CompleteSpace (C.negativeCore.Fiber x) :=
  fun x => FiniteDimensional.complete ℂ (C.negativeCore.Fiber x)

local notation "inc" => negativeInclusion g ρ a b ha hb
local notation "D" => negativeDirac g q hm hq β ρ a b ha hb
local notation "hc" => negativeCoercive g q hm hq β ρ a b ha hb

open ProPublishedFiniteKernelConsumer ProCompletedKernelConsumer ProCompletedSpectralModesConsumer
/-- The actual kernel is exactly the completed-mode kernel on the same
original H4 lift and evaluation; this identity asserts no extra smoothness. -/
theorem actualNegativeFiniteKernel_eq_completed (t : ℝ) (x y : M) :
    actualNegativeFiniteKernel (C := C) g q hm hq β ρ a b ha hb t x y =
    completedSpectralKernel
      (actualNegativeEigenbasis (C := C) g q hm hq β ρ a b ha hb)
      (energyEigenrate inc D hc)
      (negativeH4ResolventLift (C := C) g q hm hq β ρ a b ha hb) 2
      (negativeH4Evaluation (C := C) g ρ a b ha hb) t x y := by
  -- Apply the scalar-linearity lemma to the already typed right-hand kernel.
  -- This constructs an ordinary proof term; the kernel checks all alias conversions.
  run_tac Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let rhs := (← goal.getType).getAppArgs[2]!
    let args := rhs.getAppArgs
    let proof := Lean.mkAppN (Lean.mkConst ``kernel_eq_completed rhs.getAppFn.constLevels!)
      ((args.extract 0 (args.size - 5)) ++ args.extract (args.size - 4) args.size)
    goal.assign proof
    Lean.Elab.Tactic.replaceMainGoal []
#check @actualNegativeFiniteKernel_eq_completed
#print axioms actualNegativeFiniteKernel_eq_completed
#print actualNegativeFiniteKernel_eq_completed

end Negative
end Geometry
end IndexTheory.SpinCIndex.ProPublishedKernelIdentificationConsumer
