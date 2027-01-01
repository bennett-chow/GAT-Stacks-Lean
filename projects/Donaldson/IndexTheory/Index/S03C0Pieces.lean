import IndexTheory.Index.S03C0MaxPoint
import IndexTheory.Index.S03C0Abstract
import IndexTheory.Index.S03C0Kernel
import IndexTheory.Index.CompletedSWSpinorBound4
import IndexTheory.Index.RoughH5OneStepGain4
import IndexTheory.Index.SpinorH5UpperBound4
import Mathlib.Tactic.Linter

/-!
# S03 C⁰: the analytic pieces of the approximation argument

Instantiations, at every literal geometry, of the hypotheses of
`S03C0.sup_sq_le_of_approximation` that need Codex's completed carriers:

* `exists_seq_realSmoothH4`, `exists_seq_smoothH5`: sequential density of smooth one-forms in the
  real H4 coefficients and of smooth spinors in H5;
* `exists_H5_of_dirac_zero`: every zero of Codex's named H4 Dirac map
  `RoughH4CompletedOperator4.positiveH4Dirac` (real H4 coefficient) lifts to H5
  (`exists_uniform_positive_H5_lifts`);
* `reference_plus_lipschitz`: the reference D⁺ is Lipschitz H5 → H4
  (`exists_positive_smooth_H5_H4_bound`);
* `positiveFamily`, `negativeFamily`: Codex's completed H4 coefficient families
  (`exists_positiveH4_family`, `exists_negativeH4_family`); their splits and continuity are
  instantiated directly inside `S03C0.full_sup_sq_bound` (as standalone declarations their
  statements are too slow for the `checkType` linter);
* small identities.

All terms that identify Codex's instance dictionaries are built by `kernelApp%` and checked by
the kernel.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.S03C0
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open Spin4 Spin4.VariationWeitzenbock4
open MetricComplexTwoForm4 MetricTwoFormRange4 HermitianSectionH3ClosedRange
open HermitianSectionL2
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NormedAddCommGroup C6 :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin 6)))
private local instance : InnerProductSpace ℂ C6 :=
  inferInstanceAs (InnerProductSpace ℂ (EuclideanSpace ℂ (Fin 6)))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆
    (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)
private local instance exteriorFiberNormed : ∀ x, NormedAddCommGroup ((complexCore C).Fiber x) :=
  fun x => MetricComplexTwoForm4.fiberNormedAddCommGroup C x
private local instance exteriorFiberInner : ∀ x, InnerProductSpace ℂ ((complexCore C).Fiber x) :=
  fun x => MetricComplexTwoForm4.fiberInnerProductSpace C x
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp⟩

local notation "A4" => MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀
local notation "P4" => HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "P5" => HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb

/-! ### Density -/

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Smooth real one-forms are sequentially dense in the original real H4 coefficients. -/
theorem exists_seq_realSmoothH4 (x : A4) :
    ∃ α : ℕ → SmoothRealOneForm (I := I) (M := M),
      Tendsto (fun n => MetricCotangentH4Real.realSmoothH4 Q σ a₀ b₀ ha₀ hb₀ (α n)) atTop (𝓝 x) :=
  exists_seq_of_denseRange (MetricCotangentH4Real.denseRange_realSmoothH4 Q σ a₀ b₀ ha₀ hb₀) x

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Smooth positive spinors are sequentially dense in the original H5. -/
theorem exists_seq_smoothH5 (v : P5) :
    ∃ s : ℕ → PositiveSmoothL2 C g,
      Tendsto (fun n => HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors)
        (V := C.positiveCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 v) :=
  exists_seq_of_denseRange (HermitianSectionH5.denseRange_smoothEmbeddingH5
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) v

/-! ### Regularity: Dirac zeros lift to H5 -/

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem toH1_inclusion_positive (ψ : P4) :
    HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb (HermitianSectionH4.toH1 (F := positiveSpinors)
          (V := C.positiveCore.Fiber) I g ρ a b ha hb ψ) =
      HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb ψ := rfl

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem inclusion_toH4_positive (v : P5) :
    HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb v =
      HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb (HermitianSectionH5.toH4 (F := positiveSpinors)
          (V := C.positiveCore.Fiber) I g ρ a b ha hb v) := rfl

/-- Codex's uniform H5 lifts, without the bound: graph points lift to H5. -/
abbrev h5_lift_weak :=
  lift_of_uniform (RoughH5OneStepGain4.exists_uniform_positive_H5_lifts
    Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb)

/-- **H5 regularity.** Every zero of Codex's named H4 Dirac map
(`RoughH4CompletedOperator4.positiveH4Dirac`, real H4 coefficient) lies in the image of
`HermitianSectionH5.toH4`. Assembled by `kernelApp%` from Codex's H4/H1 commuting square,
transpose-graph characterization and `exists_uniform_positive_H5_lifts`. -/
abbrev exists_H5_of_dirac_zero :=
  kernelApp% lift_abstract [
    fun x ψ => RoughH4CompletedOperator4.positiveH4Dirac Q σ a₀ b₀ ha₀ hb₀ q hm hq
      ρ a b ha hb x ψ,
    ⇑(MetricCotangentH4Real.realToH3 Q σ a₀ b₀ ha₀ hb₀),
    ⇑(HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb),
    fun β v => RoughH1DiracFamily4.positiveH1Dirac Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β v,
    ⇑(HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb),
    ⇑(HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb),
    ⇑(HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb),
    ⇑(HermitianSectionH5.toH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb),
    ⇑(HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb),
    fun β => (RoughH1TransposeGraph4.positiveTransposeGraph Q σ a₀ b₀ ha₀ hb₀ q hm hq β :
      Set (PositiveL2Space C g × NegativeL2Space C g)),
    ⇑(HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb),
    RoughH4CompletedOperator4.positiveH4Dirac_inclusion Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb,
    (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb).map_zero,
    (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb).map_zero,
    RoughH1TransposeGraph4.mem_positiveTransposeGraph_iff_H1 Q σ a₀ b₀ ha₀ hb₀ q hm hq
      ρ a b ha hb,
    toH1_inclusion_positive C g ρ a b ha hb,
    h5_lift_weak C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀,
    inclusion_toH4_positive C g ρ a b ha hb,
    HermitianSectionH4.inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb]

/-! ### Small identities -/

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- The coercion of the literal curvature range into H3 is continuous. -/
theorem continuous_range_val :
    Continuous fun η : allChartRange (F := C6) (V := (complexCore C).Fiber)
        I g ρ a b ha hb imaginarySelfDual =>
      (η : HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb) :=
  continuous_subtype_val

/-! ### The completed coefficient families (Codex's unique H4 realizations) -/

/-- Codex's completed positive H4 coefficient family `A4 → (H4⁺ → H4⁻)`. -/
abbrev positiveFamily :=
  (Spin4.VariationJointCompletion4.exists_positiveH4_family Q σ a₀ b₀ ha₀ hb₀ q hm hq
    ρ a b ha hb).choose_spec.2.choose

/-- Codex's completed negative H4 coefficient family `A4 → (H4⁻ → H4⁺)`. -/
abbrev negativeFamily :=
  (Spin4.VariationJointCompletion4.exists_negativeH4_family Q σ a₀ b₀ ha₀ hb₀ q hm hq
    ρ a b ha hb).choose_spec.2.choose

/-! ### Bounds for the smooth Dirac operators -/

/-- The reference positive Dirac operator is Lipschitz from the original H5 to the original H4
(Codex's `exists_positive_smooth_H5_H4_bound`). -/
abbrev reference_plus_lipschitz :=
  kernelApp% lipschitz_of_linear_bound [
    WeakDirac4.positiveTestOperator (BundleDiracComposition4.geometricForms g q hm hq) g q hm
      (BundleDiracComposition4.geometricForms_regularity g q hm hq),
    HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb,
    HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb,
    Spin4.H5Dirac4.exists_positive_smooth_H5_H4_bound g q hm hq
      (BundleDiracComposition4.geometricForms g q hm hq)
      (BundleDiracComposition4.geometricForms_regularity g q hm hq) ρ a b ha hb]

end IndexTheory.Index.S03C0
#lint- only unusedArguments simpNF checkType synTaut
