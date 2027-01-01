import IndexTheory.Index.FiveInputsHeadline
import IndexTheory.Index.S02bLiteralFromGradient
import Mathlib.Tactic.Linter

/-!
# `DonaldsonGoal` with S02 split into Gårding and H1 gradient closure

`donaldsonGoal_of_six_inputs : AllS00aInput → AllS00bInput → AllS02aInput → AllH1GradientInput →
AllS03ZeroInput → AllS06ZeroInput → DonaldsonGoal`.

Compared with `FiveInputsHeadline.donaldsonGoal_of_five_inputs`, the S02 input (Gårding with compact
error and injectivity of the literal Coulomb d⁺ on `K4`) is replaced by two inputs:
- **S02a:** the Gårding conjunct alone (`S02bLiteralFromGradient.literalS02a`);
- **H1 gradient closure:** for every geometry, every real H1 one-form in the kernel of Codex's
  completed Coulomb operator `coulomb1 = (δ, d⁺)` is an L² limit of smooth gradients
  (`S02bFromGradient.H1GradientClosure`, the `hgrad` premise of Codex's
  `ActualH1GradientClosure4`). On a closed simply connected manifold this holds because the kernel
  consists of closed and co-closed one-forms, which vanish since b₁ = 0. It is the weak de Rham /
  Hodge input at the H1 level. Codex's `ActualK4FullBoundFromGradient4` uses the same premise for
  the full H1 bound needed by S03.

Injectivity at H4 is derived from it: `S02bLiteralFromGradient.literalS02b_of_gradient`, through
`S02bFromGradient.original_K4_eq_zero_of_dPlus`.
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
namespace IndexTheory.Index.SixInputsHeadline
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
open S00TwistReduction FiveInputsHeadline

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

variable [SimplyConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **S02a (Gårding with compact error for the literal Coulomb d⁺ on `K4`)** for every datum. -/
def S02aInput : Prop :=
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
    S02bLiteralFromGradient.literalS02a C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀

/-- **H1 gradient closure** for every metric, spin-c cocycle and cotangent cover: every real H1
one-form in the kernel of Codex's completed Coulomb operator is an L² limit of smooth gradients. -/
def H1GradientInput : Prop :=
  ∀ (g : SmoothRiemannianMetric I₄ M) (ι : Type) (C : SpinCCocycle4 I₄ M ι)
      (q : ι → ∀ x : M, MetricTangentCoframe g x)
      (hm : MatchesMetricCoframes (C := C) g q)
      (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I₄ (I₄).tangent ∞
        (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I₄ M))
        (C.baseSet i))
      (κ : Type) (Qc : MetricComplexCotangent.MetricCoframeCover g κ)
      (J₀ : Type) (_ : Fintype J₀) (σ : SmoothPartitionOfUnity J₀ I₄ M Set.univ) (a₀ b₀ : J₀ → M)
      (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt Euclidean4 (a₀ j)).source)
      (hb₀ : ∀ j, tsupport (σ j) ⊆
        (trivializationAt MetricComplexCotangent.C4 Qc.complexCore.Fiber (b₀ j)).baseSet),
    S02bFromGradient.H1GradientClosure C g q hm hq Qc σ a₀ b₀ ha₀ hb₀

omit [SimplyConnectedSpace M] in
/-- S02a and H1 gradient closure give S02 on one manifold. -/
theorem s02Input_of_parts (h2a : S02aInput (M := M)) (hg : H1GradientInput (M := M)) :
    S02Input (M := M) :=
  fun g ι C q hm hq J hJ ρ a b ha hb κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀ =>
    S02bLiteralFromGradient.literalS02Near_of_parts C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀
      (h2a g ι C q hm hq J hJ ρ a b ha hb κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀)
      (S02bLiteralFromGradient.literalS02b_of_gradient C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀
        (hg g ι C q hm hq κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀))

/-- S02a on every closed simply connected smooth 4-manifold. -/
def AllS02aInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X], S02aInput (M := X)

/-- H1 gradient closure on every closed simply connected smooth 4-manifold. -/
def AllH1GradientInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X], H1GradientInput (M := X)

/-- S02a and H1 gradient closure give the S02 input. -/
theorem allS02Input_of_parts (h2a : AllS02aInput) (hg : AllH1GradientInput) : AllS02Input :=
  fun X _ _ _ _ _ _ => s02Input_of_parts (h2a X) (hg X)

/-- **The original `DonaldsonGoal` from six independent standard inputs**, with S02 split into
the Gårding estimate and H1 gradient closure (weak de Rham, b₁ = 0). -/
theorem donaldsonGoal_of_six_inputs (ha : AllS00aInput) (hb : AllS00bInput)
    (h2a : AllS02aInput) (hg : AllH1GradientInput) (h3 : AllS03ZeroInput)
    (h6 : AllS06ZeroInput) : Donaldson.DonaldsonGoal :=
  donaldsonGoal_of_five_inputs ha hb (allS02Input_of_parts h2a hg) h3 h6

end IndexTheory.Index.SixInputsHeadline
#lint- only unusedArguments simpNF checkType synTaut
