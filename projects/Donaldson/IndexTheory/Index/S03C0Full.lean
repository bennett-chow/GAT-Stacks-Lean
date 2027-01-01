import IndexTheory.Index.S03C0Pieces
import Mathlib.Tactic.Linter

/-!
# S03 C⁰: the full-field sup bound

`full_sup_sq_bound C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ hmax`: at every geometry, from the
maximum-point input `hmax : MaxPointInput C g q`, for every real H4 coefficient `a`, positive
H4 spinor `ψ` and `η` in the literal imaginary-self-dual H3 range,
`d (a, ψ) = 0 → f (a, ψ) = η → supH4 ψ ^ 2 ≤ (2S+1)^2 + 2 * supH3 η ^ 2`,
where `d` is Codex's named joint H4 Dirac map (the function of
`InferredJointAffine4.positive_joint_calculus`), `f` is Codex's completed curvature residual
`q(ψ) - (F⁺₀ + d⁺ a)` (the function of `continuous_curvatureResidualH3`), and
`S = (exists_scalar_lower_bound g).choose`.

`full_sup_bound` is the existential form `∀ η, ∃ B ≥ 0, ∀ a ψ, d (a, ψ) = 0 → f (a, ψ) = η →
supH4 ψ ≤ B`.

Both are instances of `sup_sq_le_of_approximation`, assembled by `kernelApp%` (kernel-checked).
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


omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- The negative spinor L2 completion is Hausdorff. -/
theorem negativeL2_t2 : T2Space (NegativeL2Space C g) := inferInstance

/-- Codex's named joint H4 Dirac map `(a, ψ) ↦ D⁺_a ψ` on real H4 coefficients and positive H4
spinors, exactly as in `InferredJointAffine4.positive_joint_calculus` (the map `G` of the literal
S03 statement is its restriction to the Coulomb slice). -/
abbrev namedDirac :=
  contDiffFn% ((InferredJointAffine4.positive_joint_calculus Q σ a₀ b₀ ha₀ hb₀ q hm hq
    ρ a b ha hb).1)

/-- Codex's completed curvature residual `(a, ψ) ↦ q(ψ) - (F⁺₀ + d⁺ a)`
(`CompletedSWSpinorBound4.curvatureResidualH3`) as a map on pairs. -/
abbrev namedResidual (p : A4 × P4) :=
  CompletedSWSpinorBound4.curvatureResidualH3 C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p.1 p.2

/-- **The full-field C⁰ bound** (squared form), from the maximum-point input. -/
abbrev full_sup_sq_bound (hmax : MaxPointInput C g q) :=
  kernelApp% sup_sq_le_of_approximation [
    ⇑(MetricCotangentH4Real.realSmoothH4 Q σ a₀ b₀ ha₀ hb₀),
    ⇑(HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb),
    ⇑(HermitianSectionH5.toH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb),
    ⇑(HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb),
    namedDirac C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀,
    namedResidual C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀,
    fun α s => diracPlus g q hm hq α s,
    ⇑(HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb),
    ⇑(HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb),
    ⇑(HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb),
    fun s => HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors)
      (V := C.negativeCore.Fiber) I g ρ a b ha hb
      (WeakDirac4.positiveTestOperator (BundleDiracComposition4.geometricForms g q hm hq) g q hm
        (BundleDiracComposition4.geometricForms_regularity g q hm hq) s),
    fun x y => positiveFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ x y,
    fun α t => diracMinus g q hm hq α t,
    ⇑(HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb),
    fun x y => negativeFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ x y,
    fun s : PositiveSmoothL2 C g => ⨆ x, ‖toSection I (riemannianVolumeMeasure I M g) s x‖,
    S03Sup.supH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
    fun α s => SmoothSWSpinorCoercivity4.curvatureResidual g q hm hq α s,
    fun r : SmoothL2 (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g) =>
      ⨆ x, ‖toSection I (riemannianVolumeMeasure I M g) r x‖,
    ⇑(HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb),
    fun η : allChartRange (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb
        imaginarySelfDual =>
      (η : HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb),
    S03Sup.supH3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb,
    ⇑(HermitianSectionH3.inclusion (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb),
    (2 * (SmoothSWSpinorCoercivity4.exists_scalar_lower_bound g).choose + 1) ^ 2,
    exists_seq_realSmoothH4 g Q σ a₀ b₀ ha₀ hb₀,
    exists_seq_smoothH5 C g ρ a b ha hb,
    (HermitianSectionH5.toH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb).continuous,
    HermitianSectionH5.toH4_smoothEmbedding (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb,
    originalContinuous% ((InferredJointAffine4.positive_joint_calculus Q σ a₀ b₀ ha₀ hb₀ q hm hq
      ρ a b ha hb).1),
    CompletedSWSpinorBound4.continuous_curvatureResidualH3 C g q hm hq ρ a b ha hb
      Q σ a₀ b₀ ha₀ hb₀,
    exists_H5_of_dirac_zero C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀,
    HermitianSectionH4.h4Complete (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb,
    negativeL2_t2 C g,
    (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb).continuous,
    HermitianSectionH4.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb,
    (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb).continuous,
    (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb).map_zero,
    (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb).map_zero,
    CompletedPositiveDiracSmooth4.positive_named_smooth_L2 C g q hm hq ρ a b ha hb
      Q σ a₀ b₀ ha₀ hb₀,
    reference_plus_lipschitz C g q hm hq ρ a b ha hb,
    kernelApp% continuous_family [positiveFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀],
    kernelApp% split_of_family [
      HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb,
      fun α => diracPlus g q hm hq α,
      WeakDirac4.positiveTestOperator (BundleDiracComposition4.geometricForms g q hm hq) g q hm
        (BundleDiracComposition4.geometricForms_regularity g q hm hq),
      ⇑(MetricCotangentH4Real.realSmoothH4 Q σ a₀ b₀ ha₀ hb₀),
      ⇑(HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb),
      fun x y => positiveFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ x y,
      (Spin4.VariationJointCompletion4.exists_positiveH4_family Q σ a₀ b₀ ha₀ hb₀ q hm hq
        ρ a b ha hb).choose_spec.2.choose_spec.1.1],
    kernelApp% continuous_family [negativeFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀],
    kernelApp% family_apply_zero [negativeFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀],
    kernelApp% minus_bound_of_family [
      HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb,
      HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb,
      ⇑(HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb),
      HermitianSectionH4.toH3_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb,
      HermitianSectionH4.toH3_smoothEmbedding (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb,
      fun α => diracMinus g q hm hq α,
      WeakDirac4.negativeTestOperator (BundleDiracComposition4.geometricForms g q hm hq) g q hm
        (BundleDiracComposition4.geometricForms_regularity g q hm hq),
      ⇑(HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb),
      ⇑(MetricCotangentH4Real.realSmoothH4 Q σ a₀ b₀ ha₀ hb₀),
      fun x y => negativeFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ x y,
      (Spin4.VariationJointCompletion4.exists_negativeH4_family Q σ a₀ b₀ ha₀ hb₀ q hm hq
        ρ a b ha hb).choose_spec.2.choose_spec.1.1,
      Spin4.H4Dirac4.exists_negative_smooth_H4_H3_bound g q hm hq
        (BundleDiracComposition4.geometricForms g q hm hq)
        (BundleDiracComposition4.geometricForms_regularity g q hm hq) ρ a b ha hb],
    fun s : PositiveSmoothL2 C g => S03Sup.iSup_norm_nonneg I g s,
    S03Sup.supConst (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
    S03Sup.supConst_nonneg (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
    S03Sup.iSup_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
    S03Sup.continuous_supH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
    S03Sup.supH4_smoothEmbedding (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb,
    continuous_range_val C g ρ a b ha hb,
    S03Sup.continuous_supH3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb,
    S03Sup.supH3_smoothEmbedding (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb,
    HermitianSectionH3.inclusion_injective (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb,
    CompletedCurvatureSmooth4.curvatureResidualH3_smooth_L2 C g q hm hq ρ a b ha hb
      Q σ a₀ b₀ ha₀ hb₀,
    smooth_sup_inequality g q hm hq hmax (SmoothSWSpinorCoercivity4.exists_scalar_lower_bound g).choose
      (SmoothSWSpinorCoercivity4.exists_scalar_lower_bound g).choose_spec.2]

/-- **The full-field C⁰ bound**: for every `η` in the literal range there is `B ≥ 0` with
`supH4 ψ ≤ B` for every `(a, ψ)` with `namedDirac (a, ψ) = 0` and `namedResidual (a, ψ) = η`. -/
abbrev full_sup_bound (hmax : MaxPointInput C g q) :=
  kernelApp% exists_sup_le_of_approximation [
    namedDirac C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀,
    namedResidual C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀,
    S03Sup.supH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
    fun η : allChartRange (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb
        imaginarySelfDual =>
      (η : HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb),
    S03Sup.supH3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb,
    (2 * (SmoothSWSpinorCoercivity4.exists_scalar_lower_bound g).choose + 1) ^ 2,
    full_sup_sq_bound C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ hmax]

end IndexTheory.Index.S03C0
#lint- only unusedArguments simpNF checkType synTaut
