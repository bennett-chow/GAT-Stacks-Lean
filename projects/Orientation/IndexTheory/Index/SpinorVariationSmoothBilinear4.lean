import IndexTheory.Index.SpinorVariationFiniteProduct4
import IndexTheory.Index.SpinorVariationUniform4
import Mathlib.Tactic.Linter
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.VariationSmoothBilinear4
private def output_family {S T U Z : Type*}
    [AddCommGroup S] [Module ℝ S]
    [AddCommGroup T] [Module ℂ T]
    [AddCommGroup U] [Module ℂ U]
    [AddCommGroup Z] [Module ℂ Z] [Module ℝ Z] [IsScalarTower ℝ ℂ Z]
    (V : S → T →ₗ[ℂ] U)
    (ha : ∀ a b t, V (a+b) t = V a t + V b t)
    (hs : ∀ (r : ℝ) a t, V (r • a) t = (r : ℂ) • V a t)
    (e : U →ₗ[ℂ] Z) : S →ₗ[ℝ] (T →ₗ[ℂ] Z) where
  toFun a := e.comp (V a)
  map_add' a b := by
    ext t
    exact (congrArg e (ha a b t)).trans (e.map_add _ _)
  map_smul' r a := by
    ext t
    exact ((congrArg e (hs r a t)).trans (e.map_smul (r : ℂ) _)).trans
      (RCLike.real_smul_eq_coe_smul (K := ℂ) r _).symm

open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionH1 HermitianSectionH2
open HermitianSectionL2 HermitianSectionH3 HermitianSectionChartL2 WeakDirac4
open BundleDiracComposition4 SmoothH3Peetre4 H3Dirac4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


open MetricComplexCotangent MetricCotangentFiniteWordBounds
open VariationCompact4 VariationWeitzenbock4 HermitianScalarMultiplier
open SpinorFiniteWordBounds4 SpinorWordReconstruction4


variable {κ : Type*} (Q : MetricCoframeCover g κ)
  {JQ : Type*} [Fintype JQ] (σ : SmoothPartitionOfUnity JQ I M Set.univ) (aQ bQ : JQ → M)
  (hQa : ∀ j, tsupport (σ j) ⊆ (chartAt H (aQ j)).source)
  (hQb : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (bQ j)).baseSet)
  (dQ : M) (η : M → ℝ) (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
  (hηc : tsupport η ⊆ (chartAt H c).source)
  (hηQ : tsupport η ⊆ (trivializationAt C4 Q.complexCore.Fiber dQ).baseSet)


open VariationUniform4 VariationFiniteProduct4

/-- The actual smooth normalized determinant variation, with its original
real coefficient action and complex spinor action, valued in the literal H1. -/
def positiveH1SmoothProduct :=
  output_family (S := SmoothRealOneForm (I := I) (M := M))
    (T := PositiveSmoothL2 C g) (U := NegativeSmoothL2 C g)
    (fun β => positiveVariationSmooth (C := C) g q hm hq β)
    (positiveVariationSmooth_add (C := C) g q hm hq)
    (positiveVariationSmooth_smul (C := C) g q hm hq)
    (HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)

theorem positiveH1SmoothProduct_apply
    (β : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g) :
    positiveH1SmoothProduct g q hm hq ρ a b ha hb β s =
      HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (positiveVariationSmooth g q hm hq β s) := rfl

/-- The actual smooth normalized determinant variation, with its original
real coefficient action and complex spinor action, valued in the literal H1. -/
def negativeH1SmoothProduct :=
  output_family (S := SmoothRealOneForm (I := I) (M := M))
    (T := NegativeSmoothL2 C g) (U := PositiveSmoothL2 C g)
    (fun β => negativeVariationSmooth (C := C) g q hm hq β)
    (negativeVariationSmooth_add (C := C) g q hm hq)
    (negativeVariationSmooth_smul (C := C) g q hm hq)
    (HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)

theorem negativeH1SmoothProduct_apply
    (β : SmoothRealOneForm (I := I) (M := M)) (s : NegativeSmoothL2 C g) :
    negativeH1SmoothProduct g q hm hq ρ a b ha hb β s =
      HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (negativeVariationSmooth g q hm hq β s) := rfl

/-- One geometry-only constant controls both actual smooth mixed-linear maps
in the original real H4 coefficient norm and original H1 spinor norms. -/
theorem exists_uniform_H1_smoothProduct_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : SmoothRealOneForm (I := I) (M := M),
      (∀ s : PositiveSmoothL2 C g,
        ‖positiveH1SmoothProduct g q hm hq ρ a b ha hb β s‖ ≤
          K * ‖MetricCotangentH4Real.realSmoothH4 Q σ aQ bQ hQa hQb β‖ *
            ‖HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖negativeH1SmoothProduct g q hm hq ρ a b ha hb β s‖ ≤
          K * ‖MetricCotangentH4Real.realSmoothH4 Q σ aQ bQ hQa hQb β‖ *
            ‖HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖) := by
  have h := exists_uniform_variation_H1_joint_bound (C := C) g q hm hq ρ a b ha hb Q σ aQ bQ hQa hQb
  refine ⟨h.choose,h.choose_spec.1,?_⟩
  intro β
  constructor
  · intro s
    exact (congrArg norm (positiveH1SmoothProduct_apply g q hm hq ρ a b ha hb β s)).trans_le
      (((h.choose_spec.2 β).1 s).trans_eq (congrArg
      (fun n => h.choose*n*‖HermitianSectionH1.smoothEmbeddingH1 (F := positiveSpinors)
        (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖)
      (originalSmoothH4Size_real Q σ aQ bQ hQa hQb β)))
  · intro s
    exact (congrArg norm (negativeH1SmoothProduct_apply g q hm hq ρ a b ha hb β s)).trans_le
      (((h.choose_spec.2 β).2 s).trans_eq (congrArg
      (fun n => h.choose*n*‖HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors)
        (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖)
      (originalSmoothH4Size_real Q σ aQ bQ hQa hQb β)))

/-- The actual smooth normalized determinant variation, with its original
real coefficient action and complex spinor action, valued in the literal H2. -/
def positiveH2SmoothProduct :=
  output_family (S := SmoothRealOneForm (I := I) (M := M))
    (T := PositiveSmoothL2 C g) (U := NegativeSmoothL2 C g)
    (fun β => positiveVariationSmooth (C := C) g q hm hq β)
    (positiveVariationSmooth_add (C := C) g q hm hq)
    (positiveVariationSmooth_smul (C := C) g q hm hq)
    (HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)

theorem positiveH2SmoothProduct_apply
    (β : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g) :
    positiveH2SmoothProduct g q hm hq ρ a b ha hb β s =
      HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (positiveVariationSmooth g q hm hq β s) := rfl

/-- The actual smooth normalized determinant variation, with its original
real coefficient action and complex spinor action, valued in the literal H2. -/
def negativeH2SmoothProduct :=
  output_family (S := SmoothRealOneForm (I := I) (M := M))
    (T := NegativeSmoothL2 C g) (U := PositiveSmoothL2 C g)
    (fun β => negativeVariationSmooth (C := C) g q hm hq β)
    (negativeVariationSmooth_add (C := C) g q hm hq)
    (negativeVariationSmooth_smul (C := C) g q hm hq)
    (HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)

theorem negativeH2SmoothProduct_apply
    (β : SmoothRealOneForm (I := I) (M := M)) (s : NegativeSmoothL2 C g) :
    negativeH2SmoothProduct g q hm hq ρ a b ha hb β s =
      HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (negativeVariationSmooth g q hm hq β s) := rfl

/-- One geometry-only constant controls both actual smooth mixed-linear maps
in the original real H4 coefficient norm and original H2 spinor norms. -/
theorem exists_uniform_H2_smoothProduct_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : SmoothRealOneForm (I := I) (M := M),
      (∀ s : PositiveSmoothL2 C g,
        ‖positiveH2SmoothProduct g q hm hq ρ a b ha hb β s‖ ≤
          K * ‖MetricCotangentH4Real.realSmoothH4 Q σ aQ bQ hQa hQb β‖ *
            ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖negativeH2SmoothProduct g q hm hq ρ a b ha hb β s‖ ≤
          K * ‖MetricCotangentH4Real.realSmoothH4 Q σ aQ bQ hQa hQb β‖ *
            ‖HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖) := by
  have h := exists_uniform_variation_H2_joint_bound (C := C) g q hm hq ρ a b ha hb Q σ aQ bQ hQa hQb
  refine ⟨h.choose,h.choose_spec.1,?_⟩
  intro β
  constructor
  · intro s
    exact (congrArg norm (positiveH2SmoothProduct_apply g q hm hq ρ a b ha hb β s)).trans_le
      (((h.choose_spec.2 β).1 s).trans_eq (congrArg
      (fun n => h.choose*n*‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors)
        (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖)
      (originalSmoothH4Size_real Q σ aQ bQ hQa hQb β)))
  · intro s
    exact (congrArg norm (negativeH2SmoothProduct_apply g q hm hq ρ a b ha hb β s)).trans_le
      (((h.choose_spec.2 β).2 s).trans_eq (congrArg
      (fun n => h.choose*n*‖HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors)
        (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖)
      (originalSmoothH4Size_real Q σ aQ bQ hQa hQb β)))

/-- The actual smooth normalized determinant variation, with its original
real coefficient action and complex spinor action, valued in the literal H3. -/
def positiveH3SmoothProduct :=
  output_family (S := SmoothRealOneForm (I := I) (M := M))
    (T := PositiveSmoothL2 C g) (U := NegativeSmoothL2 C g)
    (fun β => positiveVariationSmooth (C := C) g q hm hq β)
    (positiveVariationSmooth_add (C := C) g q hm hq)
    (positiveVariationSmooth_smul (C := C) g q hm hq)
    (HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)

theorem positiveH3SmoothProduct_apply
    (β : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g) :
    positiveH3SmoothProduct g q hm hq ρ a b ha hb β s =
      HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (positiveVariationSmooth g q hm hq β s) := rfl

/-- The actual smooth normalized determinant variation, with its original
real coefficient action and complex spinor action, valued in the literal H3. -/
def negativeH3SmoothProduct :=
  output_family (S := SmoothRealOneForm (I := I) (M := M))
    (T := NegativeSmoothL2 C g) (U := PositiveSmoothL2 C g)
    (fun β => negativeVariationSmooth (C := C) g q hm hq β)
    (negativeVariationSmooth_add (C := C) g q hm hq)
    (negativeVariationSmooth_smul (C := C) g q hm hq)
    (HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)

theorem negativeH3SmoothProduct_apply
    (β : SmoothRealOneForm (I := I) (M := M)) (s : NegativeSmoothL2 C g) :
    negativeH3SmoothProduct g q hm hq ρ a b ha hb β s =
      HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (negativeVariationSmooth g q hm hq β s) := rfl

/-- One geometry-only constant controls both actual smooth mixed-linear maps
in the original real H4 coefficient norm and original H3 spinor norms. -/
theorem exists_uniform_H3_smoothProduct_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : SmoothRealOneForm (I := I) (M := M),
      (∀ s : PositiveSmoothL2 C g,
        ‖positiveH3SmoothProduct g q hm hq ρ a b ha hb β s‖ ≤
          K * ‖MetricCotangentH4Real.realSmoothH4 Q σ aQ bQ hQa hQb β‖ *
            ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖negativeH3SmoothProduct g q hm hq ρ a b ha hb β s‖ ≤
          K * ‖MetricCotangentH4Real.realSmoothH4 Q σ aQ bQ hQa hQb β‖ *
            ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖) := by
  have h := exists_uniform_variation_H3_joint_bound (C := C) g q hm hq ρ a b ha hb Q σ aQ bQ hQa hQb
  refine ⟨h.choose,h.choose_spec.1,?_⟩
  intro β
  constructor
  · intro s
    exact (congrArg norm (positiveH3SmoothProduct_apply g q hm hq ρ a b ha hb β s)).trans_le
      (((h.choose_spec.2 β).1 s).trans_eq (congrArg
      (fun n => h.choose*n*‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors)
        (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖)
      (originalSmoothH4Size_real Q σ aQ bQ hQa hQb β)))
  · intro s
    exact (congrArg norm (negativeH3SmoothProduct_apply g q hm hq ρ a b ha hb β s)).trans_le
      (((h.choose_spec.2 β).2 s).trans_eq (congrArg
      (fun n => h.choose*n*‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors)
        (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖)
      (originalSmoothH4Size_real Q σ aQ bQ hQa hQb β)))

end IndexTheory.Index.Spin4.VariationSmoothBilinear4
