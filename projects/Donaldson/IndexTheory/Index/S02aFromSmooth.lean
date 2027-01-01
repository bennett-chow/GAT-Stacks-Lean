import IndexTheory.Index.SixInputsHeadline
import IndexTheory.Index.LiteralS02aOfSmooth
import Mathlib.Tactic.Linter

/-!
# P8e: S02a from the smooth H4 Gårding estimate

- `SmoothS02aInput` (one manifold): `S02aSmoothInput.SmoothH4GardingInput` at every literal geometry,
  with the binders of `SixInputsHeadline.S02aInput`;
- `AllSmoothS02aInput`: `SmoothS02aInput` on every closed simply connected smooth 4-manifold, with the
  binders of `SixInputsHeadline.AllS02aInput`;
- `s02aInput_of_smooth : SmoothS02aInput → S02aInput` and
  `allS02aInput_of_smooth : AllSmoothS02aInput → AllS02aInput`, by
  `LiteralS02aOfSmooth.literalS02a_of_smooth` at each geometry.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Bundle DifferentialGeometry Set ContinuousLinearMap
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open IndexTheory.Analysis
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.S02aFromSmooth
open IndexTheory IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
open ProSuppliedConnectionConsumer ProPublishedChernWeilIndexConsumer
open ProPublishedEnergySpacesConsumer
open ProSignatureCarrierConsumer
open DifferentialGeometry.DifferentialForm
open IndexTheory.SpinCIndex.NaturalIntegralPairing4 IndexTheory.SpinCIndex.IntegralSignatureCalibration4
open IntegralTangentChartOrientation4
open ConditionalSWBoundGoalCanonical ConditionalSWBoundGoalSignFree ConditionalSWBoundGoalBounded
open ConditionalSWBoundGoalNear ConditionalSWBoundGoalSplit ConditionalSWBoundGoalAir S00CoreReduction
open S00TwistReduction FiveInputsHeadline SixInputsHeadline

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩

local notation "I₄" => 𝓘(ℝ, Euclidean4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold I₄ ∞ M] [T2Space M] [CompactSpace M]

private local instance : SigmaCompactSpace M := inferInstance
private local instance : BoundarylessManifold I₄ M := inferInstance
private local instance : T2Space (TangentBundle I₄ M) := inferInstance

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **The smooth H4 Gårding estimate with a vanishing error term** at every literal geometry on one
manifold, with the binders of `SixInputsHeadline.S02aInput`. -/
def SmoothS02aInput : Prop :=
  ∀ (g : SmoothRiemannianMetric I₄ M) (ι : Type) (C : SpinCCocycle4 I₄ M ι)
      (q : ι → ∀ x : M, MetricTangentCoframe g x)
      (hm : MatchesMetricCoframes (C := C) g q)
      (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I₄ (I₄).tangent ∞
        (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I₄ M))
        (C.baseSet i))
      (J : Type) (_ : Fintype J) (ρ : SmoothPartitionOfUnity J I₄ M Set.univ) (a b : J → M)
      (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt Euclidean4 (a j)).source)
      (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
      (κ : Type) (Qc : MetricComplexCotangent.MetricCoframeCover g κ)
      (J₀ : Type) (_ : Fintype J₀) (σ : SmoothPartitionOfUnity J₀ I₄ M Set.univ) (a₀ b₀ : J₀ → M)
      (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt Euclidean4 (a₀ j)).source)
      (hb₀ : ∀ j, tsupport (σ j) ⊆
        (trivializationAt MetricComplexCotangent.C4 Qc.complexCore.Fiber (b₀ j)).baseSet),
    S02aSmoothInput.SmoothH4GardingInput C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀

/-- On one manifold, the smooth H4 estimate gives S02a. -/
theorem s02aInput_of_smooth (h : SmoothS02aInput (M := M)) : S02aInput (M := M) :=
  fun g ι C q hm hq J hJ ρ a b ha hb κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀ =>
    LiteralS02aOfSmooth.literalS02a_of_smooth C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀
      (h g ι C q hm hq J hJ ρ a b ha hb κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀)

/-- The smooth H4 Gårding estimate on every closed simply connected smooth 4-manifold, with the
binders of `SixInputsHeadline.AllS02aInput`. -/
def AllSmoothS02aInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X], SmoothS02aInput (M := X)

/-- **S02a from the smooth H4 Gårding estimate.** -/
theorem allS02aInput_of_smooth (h : AllSmoothS02aInput) : AllS02aInput :=
  fun X _ _ _ _ _ _ => s02aInput_of_smooth (h X)

end IndexTheory.Index.S02aFromSmooth
#lint- only unusedArguments simpNF checkType synTaut
