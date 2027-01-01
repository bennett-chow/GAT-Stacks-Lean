import IndexTheory.Index.SixInputsHeadline
import IndexTheory.Index.H1KernelVanish
import Mathlib.Tactic.Linter

/-!
# The six-input headline with the H1 input as vanishing of closed and co-closed one-forms

`donaldsonGoal_of_six_inputs_vanish : AllS00aInput → AllS00bInput → AllS02aInput →
AllH1VanishInput → AllS03ZeroInput → AllS06ZeroInput → DonaldsonGoal`.

`AllH1VanishInput`: on every closed simply connected smooth 4-manifold, for every metric, spin-c
cocycle, coframes and cotangent cover, every completed closed and co-closed real H1 one-form
vanishes (`H1KernelVanish.H1ClosedCoclosedVanish`). This is b₁ = 0 for H1 one-forms. It is
equivalent to `SixInputsHeadline.AllH1GradientInput` (`allH1GradientInput_iff_vanish`).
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
namespace IndexTheory.Index.SixInputsVanish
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

variable [SimplyConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Vanishing of closed and co-closed H1 one-forms** for every metric, spin-c cocycle and
cotangent cover. -/
def H1VanishInput : Prop :=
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
    H1KernelVanish.H1ClosedCoclosedVanish C g q hm hq Qc σ a₀ b₀ ha₀ hb₀

omit [SimplyConnectedSpace M] in
/-- On one manifold, H1 gradient closure is equivalent to the vanishing of closed and co-closed H1
one-forms. -/
theorem h1GradientInput_iff_vanish : H1GradientInput (M := M) ↔ H1VanishInput (M := M) :=
  ⟨fun h g ι C q hm hq κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀ =>
      (H1KernelVanish.h1GradientClosure_iff_vanish C g q hm hq Qc σ a₀ b₀ ha₀ hb₀).mp
        (h g ι C q hm hq κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀),
    fun h g ι C q hm hq κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀ =>
      (H1KernelVanish.h1GradientClosure_iff_vanish C g q hm hq Qc σ a₀ b₀ ha₀ hb₀).mpr
        (h g ι C q hm hq κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀)⟩

/-- Vanishing of closed and co-closed H1 one-forms on every closed simply connected smooth
4-manifold. -/
def AllH1VanishInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X], H1VanishInput (M := X)

/-- The two forms of the H1 input are equivalent. -/
theorem allH1GradientInput_iff_vanish : AllH1GradientInput ↔ AllH1VanishInput :=
  ⟨fun h X _ _ _ _ _ _ => h1GradientInput_iff_vanish.mp (h X),
    fun h X _ _ _ _ _ _ => h1GradientInput_iff_vanish.mpr (h X)⟩

/-- **The original `DonaldsonGoal` from six independent standard inputs**, with the H1 input
stated as the vanishing of closed and co-closed H1 one-forms (b₁ = 0). -/
theorem donaldsonGoal_of_six_inputs_vanish (ha : AllS00aInput) (hb : AllS00bInput)
    (h2a : AllS02aInput) (hv : AllH1VanishInput) (h3 : AllS03ZeroInput)
    (h6 : AllS06ZeroInput) : Donaldson.DonaldsonGoal :=
  donaldsonGoal_of_six_inputs ha hb h2a (allH1GradientInput_iff_vanish.mpr hv) h3 h6

end IndexTheory.Index.SixInputsVanish
#lint- only unusedArguments simpNF checkType synTaut
