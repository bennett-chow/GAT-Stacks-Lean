import IndexTheory.Index.LiteralS06FieldGlueT3
import IndexTheory.Index.S06FieldHeadline
import Mathlib.Tactic.Linter

/-!
# S06Zero from Air's kernel field guarded by the Coulomb inverse

The guarded version of `S06FieldHeadline`. `LiteralS06FieldGlueT3.literalS06FieldZeroT3` asks for
`∀ η, KernelOrientationNear G₀ f1₀ 0 η` only under the Coulomb-inverse telescope `∀ T3 hr hl` of
`LiteralSWInputsSplitZero.literalS06Zero`, so it asks for no more than the target needs.

* `S06FieldZeroInputT3` / `QuotientOrientationFieldInputT3`: quantified exactly like
  `S06ZeroInput` / `AllS06ZeroInput`, with body `literalS06FieldZeroT3`.
* `allS06ZeroInput_of_quotientFieldT3 : QuotientOrientationFieldInputT3 → AllS06ZeroInput`.
* `quotientOrientationFieldInputT3_of_quotientField : QuotientOrientationFieldInput →
  QuotientOrientationFieldInputT3`: the unguarded input is stronger.
* `donaldsonGoal_of_s02a_s03_fieldT3 : AllS02aInput → AllS03ZeroInput →
  QuotientOrientationFieldInputT3 → DonaldsonGoal`, from
  `ThreeInputsHeadline.donaldsonGoal_of_three_inputs`.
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
namespace IndexTheory.Index.S06FieldHeadlineT3
open IndexTheory IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
open ProSuppliedConnectionConsumer ProPublishedChernWeilIndexConsumer
open ProPublishedEnergySpacesConsumer
open ProSignatureCarrierConsumer
open DifferentialGeometry.DifferentialForm
open IndexTheory.SpinCIndex.NaturalIntegralPairing4 IndexTheory.SpinCIndex.IntegralSignatureCalibration4
open IntegralTangentChartOrientation4
open FiveInputsHeadline SixInputsHeadline S06FieldHeadline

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

/-- **S06 field guarded by the Coulomb inverse** for the unperturbed literal SW maps (β = 0, u = 0),
for every datum: `LiteralS06FieldGlueT3.literalS06FieldZeroT3`. -/
def S06FieldZeroInputT3 : Prop :=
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
    LiteralS06FieldGlueT3.literalS06FieldZeroT3 C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀

/-- The guarded S06 field on every closed simply connected smooth 4-manifold. -/
def QuotientOrientationFieldInputT3 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X], S06FieldZeroInputT3 (M := X)

/-- **S06Zero from the guarded kernel field.** -/
theorem allS06ZeroInput_of_quotientFieldT3 (h : QuotientOrientationFieldInputT3) :
    AllS06ZeroInput :=
  fun X _ _ _ _ _ _ g ι C q hm hq J hJ ρ a b ha hb κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀ =>
    LiteralS06FieldGlueT3.literalS06Zero_of_fieldT3 C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀
      (h X g ι C q hm hq J hJ ρ a b ha hb κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀)

/-- The unguarded field input gives the guarded one. -/
theorem quotientOrientationFieldInputT3_of_quotientField (h : QuotientOrientationFieldInput) :
    QuotientOrientationFieldInputT3 :=
  fun X _ _ _ _ _ _ g ι C q hm hq J hJ ρ a b ha hb κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀ =>
    LiteralS06FieldGlueT3.literalS06FieldZeroT3_of_field C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀
      hb₀ (h X g ι C q hm hq J hJ ρ a b ha hb κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀)

/-- **`DonaldsonGoal` from S02a, S03Zero and the guarded S06 kernel field.** -/
theorem donaldsonGoal_of_s02a_s03_fieldT3 (h2a : AllS02aInput) (h3 : AllS03ZeroInput)
    (h6 : QuotientOrientationFieldInputT3) : Donaldson.DonaldsonGoal :=
  ThreeInputsHeadline.donaldsonGoal_of_three_inputs h2a h3 (allS06ZeroInput_of_quotientFieldT3 h6)

end IndexTheory.Index.S06FieldHeadlineT3
#lint- only unusedArguments simpNF checkType synTaut
