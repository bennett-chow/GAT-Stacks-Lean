import IndexTheory.Index.LiteralS06FieldGlue
import IndexTheory.Index.ThreeInputsHeadline
import Mathlib.Tactic.Linter

/-!
# S06Zero from Air's kernel field, and `DonaldsonGoal` from S02a, S03Zero and the field

`FiveInputsHeadline.AllS06ZeroInput` asks, for every datum on every closed simply connected
smooth 4-manifold, for `LiteralSWInputsSplitZero.literalS06Zero`: orientability of Codex's
irreducible atlases near compact sets, for the unperturbed literal SW maps and every Coulomb
inverse. The S06 glue (`S06GlueAssembly.orientableAtlasNear_of_kernelField`, instantiated at the
literal data by `LiteralS06FieldGlue.literalS06Zero_of_field`) derives it from Air's interface
`S06FieldInterface.KernelOrientationNear` for the literal maps.

* `S06FieldZeroInput` / `QuotientOrientationFieldInput`: quantified exactly like
  `S06ZeroInput` / `AllS06ZeroInput`, with body `LiteralS06FieldGlue.literalS06FieldZero`
  (`∀ η, KernelOrientationNear G₀ f1₀ 0 η` for the literal maps at `β = 0`, `u = 0`).
* `allS06ZeroInput_of_quotientField : QuotientOrientationFieldInput → AllS06ZeroInput`.
* `allS06ZeroInput_of_generic : S06FieldInputs.GenericKernelFieldInput → AllS06ZeroInput`.
  The generic input is false as stated (see `S06FieldInputs`); this reduction only records that
  the literal data are SW-shaped data.
* `donaldsonGoal_of_s02a_s03_field : AllS02aInput → AllS03ZeroInput →
  QuotientOrientationFieldInput → DonaldsonGoal`, from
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
namespace IndexTheory.Index.S06FieldHeadline
open IndexTheory IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
open ProSuppliedConnectionConsumer ProPublishedChernWeilIndexConsumer
open ProPublishedEnergySpacesConsumer
open ProSignatureCarrierConsumer
open DifferentialGeometry.DifferentialForm
open IndexTheory.SpinCIndex.NaturalIntegralPairing4 IndexTheory.SpinCIndex.IntegralSignatureCalibration4
open IntegralTangentChartOrientation4
open FiveInputsHeadline SixInputsHeadline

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

/-- **S06 field (Air's kernel orientation near compact sets)** for the unperturbed literal SW
maps (β = 0, u = 0), for every datum: `LiteralS06FieldGlue.literalS06FieldZero`. -/
def S06FieldZeroInput : Prop :=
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
    LiteralS06FieldGlue.literalS06FieldZero C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀

/-- The S06 field on every closed simply connected smooth 4-manifold. -/
def QuotientOrientationFieldInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X], S06FieldZeroInput (M := X)

/-- **S06Zero from the kernel field.** -/
theorem allS06ZeroInput_of_quotientField (h : QuotientOrientationFieldInput) : AllS06ZeroInput :=
  fun X _ _ _ _ _ _ g ι C q hm hq J hJ ρ a b ha hb κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀ =>
    LiteralS06FieldGlue.literalS06Zero_of_field C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀
      (h X g ι C q hm hq J hJ ρ a b ha hb κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀)

/-- S06Zero from the generic kernel-field input (which is false as stated; see
`S06FieldInputs`). -/
theorem allS06ZeroInput_of_generic (h : S06FieldInputs.GenericKernelFieldInput) :
    AllS06ZeroInput :=
  fun _ _ _ _ _ _ _ g _ C q hm hq _ _ ρ a b ha hb _ Qc _ _ σ a₀ b₀ ha₀ hb₀ =>
    LiteralS06FieldGlue.literalS06Zero_of_generic C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀ h

/-- **`DonaldsonGoal` from S02a, S03Zero and the S06 kernel field.** -/
theorem donaldsonGoal_of_s02a_s03_field (h2a : AllS02aInput) (h3 : AllS03ZeroInput)
    (h6 : QuotientOrientationFieldInput) : Donaldson.DonaldsonGoal :=
  ThreeInputsHeadline.donaldsonGoal_of_three_inputs h2a h3 (allS06ZeroInput_of_quotientField h6)

end IndexTheory.Index.S06FieldHeadline
#lint- only unusedArguments simpNF checkType synTaut
