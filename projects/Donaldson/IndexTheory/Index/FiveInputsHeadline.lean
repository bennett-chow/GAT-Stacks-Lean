import IndexTheory.Index.S00TwistReduction
import IndexTheory.Index.LiteralSWInputsSplitZero
import Mathlib.Tactic.Linter

/-!
# `DonaldsonGoal` from five independent standard inputs

`donaldsonGoal_of_five_inputs : AllS00aInput → AllS00bInput → AllS02Input → AllS03ZeroInput →
AllS06ZeroInput → DonaldsonGoal`. The five inputs:
- **S00a:** one spin-c structure with matching smooth coframes positive for the canonical
  orientation;
- **S00b:** twisting realizes `c⁺ + 2a` for every `a`;
- **S02:** Gårding with compact error and injectivity of the literal Coulomb d⁺ on `K4`;
- **S03:** the uniform coefficient-H4 bound for the unperturbed literal SW equations (background
  β = 0, base spinor u = 0);
- **S06:** for the same unperturbed equations and every Coulomb inverse, orientability of Codex's
  irreducible atlases near compact sets.

S02, S03 and S06 are stated for every spin-c datum on every closed simply connected smooth
4-manifold. S03 and S06 are separated by taking β = u = 0
(`LiteralSWInputsSplitZero.literalS03S06Near_of_zero`). No Chern–Weil input and no Wu formula are
needed, because Air's unconditional index theorem replaces both.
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
namespace IndexTheory.Index.FiveInputsHeadline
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
open S00TwistReduction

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

/-- **S03 (the uniform coefficient-H4 bound)** for the unperturbed literal SW maps (β = 0, u = 0), for
every datum. -/
def S03ZeroInput : Prop :=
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
    LiteralSWInputsSplitZero.literalS03Zero C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀

/-- **S06 (orientability near compact sets, for every Coulomb inverse)** for the unperturbed literal SW
maps (β = 0, u = 0), for every datum. -/
def S06ZeroInput : Prop :=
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
    LiteralSWInputsSplitZero.literalS06Zero C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀

/-- S03 on every closed simply connected smooth 4-manifold. -/
def AllS03ZeroInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X], S03ZeroInput (M := X)

/-- S06 on every closed simply connected smooth 4-manifold. -/
def AllS06ZeroInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X], S06ZeroInput (M := X)

/-- S03 and S06 at the zero background give the combined S03/S06 input. -/
theorem allS03S06Input_of_zero (h3 : AllS03ZeroInput) (h6 : AllS06ZeroInput) : AllS03S06Input :=
  fun X _ _ _ _ _ _ g ι C q hm hq J hJ ρ a b ha hb κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀ =>
    LiteralSWInputsSplitZero.literalS03S06Near_of_zero C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀
      (h3 X g ι C q hm hq J hJ ρ a b ha hb κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀)
      (h6 X g ι C q hm hq J hJ ρ a b ha hb κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀)

/-- **The original `DonaldsonGoal` from five independent standard inputs.** -/
theorem donaldsonGoal_of_five_inputs (ha : AllS00aInput) (hb : AllS00bInput) (h2 : AllS02Input)
    (h3 : AllS03ZeroInput) (h6 : AllS06ZeroInput) : Donaldson.DonaldsonGoal :=
  donaldsonGoal_of_twist_inputs ha hb h2 (allS03S06Input_of_zero h3 h6)

end IndexTheory.Index.FiveInputsHeadline
#lint- only unusedArguments simpNF checkType synTaut
