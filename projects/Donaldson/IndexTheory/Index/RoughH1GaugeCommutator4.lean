import IndexTheory.Index.RoughVariationScalarCommutation4
import IndexTheory.Index.SpinorZeroOrderH1Bound4
import IndexTheory.Index.RoughH1DiracFamily4
import IndexTheory.Index.RoughVariationL2Adjoint4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
private theorem add_commutator {Y : Type*} [AddCommGroup Y]
    (a b c d e f : Y) (h₁ : a = b + c) (h₂ : d = e) (h₃ : f = b + e) :
    a + d = f + c := by
  rw [h₁, h₂, h₃]
  abel

private theorem green_of_add {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (u : E) (v : F) (P p q : F) (N r s : E)
    (hP : P = p + q) (hN : N = r + s)
    (h₀ : inner ℂ p v = inner ℂ u r)
    (hV : inner ℂ q v = inner ℂ u s) : inner ℂ P v = inner ℂ u N := by
  rw [hP, hN, inner_add_left, inner_add_right, h₀, hV]

namespace IndexTheory.Index.RoughH1GaugeCommutator4
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH3Real
open scoped Manifold ContDiff Topology
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open Spin4 Spin4.VariationUniform4 Spin4.VariationCompact4 Spin4.VariationWeitzenbock4
variable {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [SigmaCompactSpace M] [BoundarylessManifold I M]
open IndexTheory.Index.SpinorVariationH3Bound4
open HermitianSectionH1 Spin4.H1Dirac4 Spin4.BundleDiracComposition4
variable {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp⟩
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance positiveH1Complete : CompleteSpace
    (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :=
  HermitianSectionH1.h1Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd
private local instance negativeH1Complete : CompleteSpace
    (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :=
  HermitianSectionH1.h1Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd
open HermitianScalarMultiplier WeakLocalization4 ZeroOrderH1Four WeakDirac4
open IndexTheory.Index.RoughVariationScalarCommutation4
variable {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)

/-- The unique actual original-H1 multiplier supplied by the fixed-smooth producer. -/
def positiveScalarH1 := (exists_unique_positiveScalarH1 (C := C) g q hm hq η c d hc hd hχ).choose_spec.2.exists.choose

theorem positiveScalarH1_smooth (s : PositiveSmoothL2 C g) :
    positiveScalarH1 q hm hq η c d hc hd hχ (smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd s) = smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s) :=
  (exists_unique_positiveScalarH1 (C := C) g q hm hq η c d hc hd hχ).choose_spec.2.exists.choose_spec.1 s

theorem positiveScalarH1_inclusion (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :
    inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (positiveScalarH1 q hm hq η c d hc hd hχ u) = multiplierL2 I (riemannianVolumeMeasure I M g) hχ (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u) :=
  (exists_unique_positiveScalarH1 (C := C) g q hm hq η c d hc hd hχ).choose_spec.2.exists.choose_spec.2.1 u

private theorem positive_reference_scalar (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :
    Spin4.H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd (positiveScalarH1 q hm hq η c d hc hd hχ u) =
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ (Spin4.H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd u) + positiveCutoffSymbolL2 g q hm hq hχ (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u) := by
  apply isClosed_property (denseRange_smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (isClosed_eq
      ((Spin4.H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd).continuous.comp (positiveScalarH1 q hm hq η c d hc hd hχ).continuous)
      (((multiplierL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I (riemannianVolumeMeasure I M g) hχ).continuous.comp (Spin4.H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd).continuous).add
        ((positiveCutoffSymbolL2 g q hm hq hχ).continuous.comp (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd).continuous)))
  intro s
  change Spin4.H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd (positiveScalarH1 q hm hq η c d hc hd hχ (smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd s)) = _
  calc
    _ = Spin4.H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd (smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) := congrArg (Spin4.H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd) (positiveScalarH1_smooth q hm hq η c d hc hd hχ s)
    _ = negativeSmoothEmbedding C g (positiveTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) :=
      Spin4.H1Dirac4.positiveH1Dirac_smooth C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)
    _ = negativeSmoothEmbedding C g (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ (positiveTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) s) + positiveCutoffSymbolSmooth g q hm hq hχ s) :=
      congrArg (negativeSmoothEmbedding C g) (positiveTestOperator_cutoff g q hm hq hχ (geometricForms g q hm hq) (geometricForms_regularity g q hm hq) s)
    _ = _ := by
      have hD := Spin4.H1Dirac4.positiveH1Dirac_smooth C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd s
      have hM := multiplierL2_smooth (F := negativeSpinors) (V := C.negativeCore.Fiber) I (riemannianVolumeMeasure I M g) hχ
        (positiveTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) s)
      have hC := positiveCutoffSymbolL2_smooth g q hm hq hχ s
      have hi := inclusion_smoothEmbedding (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd s
      exact ((negativeSmoothEmbedding C g).map_add _ _).trans
        (congrArg₂ (· + ·)
          (hM.symm.trans (congrArg (multiplierL2 I (riemannianVolumeMeasure I M g) hχ) hD.symm))
          (hC.symm.trans (congrArg (positiveCutoffSymbolL2 g q hm hq hχ) hi.symm)))

/-- The genuine rough coefficient family satisfies the original-H1 scalar commutator. -/
theorem positiveH1Dirac_scalar (β : realH3Subspace Q ρ a b ha hb) (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :
    RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β (positiveScalarH1 q hm hq η c d hc hd hχ u) =
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ (RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u) +
        positiveCutoffSymbolL2 g q hm hq hχ (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u) := by
  change Spin4.H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd (positiveScalarH1 q hm hq η c d hc hd hχ u) + positiveVariationH3 Q ρ a b ha hb q hm hq β (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (positiveScalarH1 q hm hq η c d hc hd hχ u)) =
    multiplierL2 I (riemannianVolumeMeasure I M g) hχ (Spin4.H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd u + positiveVariationH3 Q ρ a b ha hb q hm hq β (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u)) + _
  exact add_commutator _ _ _ _ _ _
    (positive_reference_scalar q hm hq η c d hc hd hχ u)
    ((congrArg (positiveVariationH3 Q ρ a b ha hb q hm hq β)
      (positiveScalarH1_inclusion q hm hq η c d hc hd hχ u)).trans
        (positiveVariationH3_scalar Q ρ a b ha hb q hm hq hχ β
          (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u)))
    ((multiplierL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I
      (riemannianVolumeMeasure I M g) hχ).map_add _ _)

/-- The unique actual original-H1 multiplier supplied by the fixed-smooth producer. -/
def negativeScalarH1 := (exists_unique_negativeScalarH1 (C := C) g q hm hq η c d hc hd hχ).choose_spec.2.exists.choose

theorem negativeScalarH1_smooth (s : NegativeSmoothL2 C g) :
    negativeScalarH1 q hm hq η c d hc hd hχ (smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd s) = smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s) :=
  (exists_unique_negativeScalarH1 (C := C) g q hm hq η c d hc hd hχ).choose_spec.2.exists.choose_spec.1 s

theorem negativeScalarH1_inclusion (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :
    inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (negativeScalarH1 q hm hq η c d hc hd hχ u) = multiplierL2 I (riemannianVolumeMeasure I M g) hχ (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u) :=
  (exists_unique_negativeScalarH1 (C := C) g q hm hq η c d hc hd hχ).choose_spec.2.exists.choose_spec.2.1 u

private theorem negative_reference_scalar (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :
    Spin4.H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd (negativeScalarH1 q hm hq η c d hc hd hχ u) =
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ (Spin4.H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd u) + negativeCutoffSymbolL2 g q hm hq hχ (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u) := by
  apply isClosed_property (denseRange_smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (isClosed_eq
      ((Spin4.H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd).continuous.comp (negativeScalarH1 q hm hq η c d hc hd hχ).continuous)
      (((multiplierL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I (riemannianVolumeMeasure I M g) hχ).continuous.comp (Spin4.H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd).continuous).add
        ((negativeCutoffSymbolL2 g q hm hq hχ).continuous.comp (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).continuous)))
  intro s
  change Spin4.H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd (negativeScalarH1 q hm hq η c d hc hd hχ (smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd s)) = _
  calc
    _ = Spin4.H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd (smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) := congrArg (Spin4.H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd) (negativeScalarH1_smooth q hm hq η c d hc hd hχ s)
    _ = positiveSmoothEmbedding C g (negativeTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) :=
      Spin4.H1Dirac4.negativeH1Dirac_smooth C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)
    _ = positiveSmoothEmbedding C g (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ (negativeTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) s) + negativeCutoffSymbolSmooth g q hm hq hχ s) :=
      congrArg (positiveSmoothEmbedding C g) (negativeTestOperator_cutoff g q hm hq hχ (geometricForms g q hm hq) (geometricForms_regularity g q hm hq) s)
    _ = _ := by
      have hD := Spin4.H1Dirac4.negativeH1Dirac_smooth C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd s
      have hM := multiplierL2_smooth (F := positiveSpinors) (V := C.positiveCore.Fiber) I (riemannianVolumeMeasure I M g) hχ
        (negativeTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) s)
      have hC := negativeCutoffSymbolL2_smooth g q hm hq hχ s
      have hi := inclusion_smoothEmbedding (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd s
      exact ((positiveSmoothEmbedding C g).map_add _ _).trans
        (congrArg₂ (· + ·)
          (hM.symm.trans (congrArg (multiplierL2 I (riemannianVolumeMeasure I M g) hχ) hD.symm))
          (hC.symm.trans (congrArg (negativeCutoffSymbolL2 g q hm hq hχ) hi.symm)))

/-- The genuine rough coefficient family satisfies the original-H1 scalar commutator. -/
theorem negativeH1Dirac_scalar (β : realH3Subspace Q ρ a b ha hb) (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :
    RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β (negativeScalarH1 q hm hq η c d hc hd hχ u) =
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ (RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u) +
        negativeCutoffSymbolL2 g q hm hq hχ (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u) := by
  change Spin4.H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd (negativeScalarH1 q hm hq η c d hc hd hχ u) + negativeVariationH3 Q ρ a b ha hb q hm hq β (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (negativeScalarH1 q hm hq η c d hc hd hχ u)) =
    multiplierL2 I (riemannianVolumeMeasure I M g) hχ (Spin4.H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd u + negativeVariationH3 Q ρ a b ha hb q hm hq β (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u)) + _
  exact add_commutator _ _ _ _ _ _
    (negative_reference_scalar q hm hq η c d hc hd hχ u)
    ((congrArg (negativeVariationH3 Q ρ a b ha hb q hm hq β)
      (negativeScalarH1_inclusion q hm hq η c d hc hd hχ u)).trans
        (negativeVariationH3_scalar Q ρ a b ha hb q hm hq hχ β
          (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u)))
    ((multiplierL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I
      (riemannianVolumeMeasure I M g) hχ).map_add _ _)

/-- The actual rough family has the original complex L2 Green pairing. -/
abbrev rough_h1_green (β : realH3Subspace Q ρ a b ha hb)
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :=
  green_of_add (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u) (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v)
    (RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u)
    (Spin4.H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) η c d hc hd u)
    (positiveVariationH3 Q ρ a b ha hb q hm hq β (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u))
    (RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β v)
    (Spin4.H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) η c d hc hd v)
    (negativeVariationH3 Q ρ a b ha hb q hm hq β (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v)) rfl rfl
    (Spin4.H1Dirac4.reference_h1_green C g q hm η c d hc hd hq u v)
    (RoughVariationL2Adjoint4.variationH3_inner Q ρ a b ha hb q hm hq β
      (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u) (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v))

private theorem half_cutoff {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (v : Y) :
    (Complex.I / 2 : ℂ) • ((-2 * Complex.I : ℂ) • v) = v := by
  rw [smul_smul]
  have h : (Complex.I / 2 : ℂ) * (-2 * Complex.I) = 1 := by
    calc
      _ = -(Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I]; norm_num
  rw [h,one_smul]

/-- The exact imaginary gauge direction has the genuine i/2 determinant normalization. -/
theorem positive_exact_gauge_image (β : realH3Subspace Q ρ a b ha hb)
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (hu : RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u = 0) :
    RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β ((Complex.I / 2 : ℂ) • positiveScalarH1 q hm hq η c d hc hd hχ u) = positiveVariationL2 g q hm hq (cutoffDifferential hχ) (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u) := by
  have hc₁ := positiveH1Dirac_scalar Q ρ a b ha hb q hm hq η c d hc hd hχ β u
  have hc₂ : RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β (positiveScalarH1 q hm hq η c d hc hd hχ u) = positiveCutoffSymbolL2 g q hm hq hχ (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u) :=
    hc₁.trans ((congrArg (fun z => z + positiveCutoffSymbolL2 g q hm hq hχ (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u))
      ((congrArg (multiplierL2 I (riemannianVolumeMeasure I M g) hχ) hu).trans (map_zero _))).trans (zero_add _))
  calc
    _ = (Complex.I / 2 : ℂ) • RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β (positiveScalarH1 q hm hq η c d hc hd hχ u) := map_smul _ _ _
    _ = (Complex.I / 2 : ℂ) • positiveCutoffSymbolL2 g q hm hq hχ (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u) := congrArg ((Complex.I / 2 : ℂ) • ·) hc₂
    _ = _ := by
      simpa only [positiveCutoffSymbolL2, smul_apply] using half_cutoff (positiveVariationL2 g q hm hq (cutoffDifferential hχ) (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u))

/-- Opposite actual rough kernels annihilate the exact smooth imaginary gauge direction. -/
theorem positive_exact_gauge_pairing_zero (β : realH3Subspace Q ρ a b ha hb)
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (hu : RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u = 0) (hv : RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β v = 0) :
    inner ℂ (positiveVariationL2 g q hm hq (cutoffDifferential hχ) (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u)) (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v) = 0 := by
  let w := (Complex.I / 2 : ℂ) • positiveScalarH1 q hm hq η c d hc hd hχ u
  have he := positive_exact_gauge_image Q ρ a b ha hb q hm hq η c d hc hd hχ β u hu
  have hg := rough_h1_green Q ρ a b ha hb q hm hq η c d hc hd β w v
  exact (congrArg (fun z => inner ℂ z (inclusion I g η c d hc hd v)) he.symm).trans
    (hg.trans ((congrArg (inner ℂ (inclusion I g η c d hc hd w)) hv).trans (inner_zero_right _)))

/-- The exact imaginary gauge direction has the genuine i/2 determinant normalization. -/
theorem negative_exact_gauge_image (β : realH3Subspace Q ρ a b ha hb)
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) (hu : RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u = 0) :
    RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β ((Complex.I / 2 : ℂ) • negativeScalarH1 q hm hq η c d hc hd hχ u) = negativeVariationL2 g q hm hq (cutoffDifferential hχ) (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u) := by
  have hc₁ := negativeH1Dirac_scalar Q ρ a b ha hb q hm hq η c d hc hd hχ β u
  have hc₂ : RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β (negativeScalarH1 q hm hq η c d hc hd hχ u) = negativeCutoffSymbolL2 g q hm hq hχ (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u) :=
    hc₁.trans ((congrArg (fun z => z + negativeCutoffSymbolL2 g q hm hq hχ (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u))
      ((congrArg (multiplierL2 I (riemannianVolumeMeasure I M g) hχ) hu).trans (map_zero _))).trans (zero_add _))
  calc
    _ = (Complex.I / 2 : ℂ) • RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β (negativeScalarH1 q hm hq η c d hc hd hχ u) := map_smul _ _ _
    _ = (Complex.I / 2 : ℂ) • negativeCutoffSymbolL2 g q hm hq hχ (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u) := congrArg ((Complex.I / 2 : ℂ) • ·) hc₂
    _ = _ := by
      simpa only [negativeCutoffSymbolL2, smul_apply] using half_cutoff (negativeVariationL2 g q hm hq (cutoffDifferential hχ) (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u))

/-- Opposite actual rough kernels annihilate the exact smooth imaginary gauge direction. -/
theorem negative_exact_gauge_pairing_zero (β : realH3Subspace Q ρ a b ha hb)
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) (v : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (hu : RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u = 0) (hv : RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β v = 0) :
    inner ℂ (negativeVariationL2 g q hm hq (cutoffDifferential hχ) (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u)) (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v) = 0 := by
  let w := (Complex.I / 2 : ℂ) • negativeScalarH1 q hm hq η c d hc hd hχ u
  have he := negative_exact_gauge_image Q ρ a b ha hb q hm hq η c d hc hd hχ β u hu
  have hg := rough_h1_green Q ρ a b ha hb q hm hq η c d hc hd β v w
  have hgr : inner ℂ (RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β w)
      (inclusion I g η c d hc hd v) =
      inner ℂ (inclusion I g η c d hc hd w)
        (RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β v) := by
    have h := congrArg star hg
    simpa only [← starRingEnd_apply, inner_conj_symm] using h.symm
  exact (congrArg (fun z => inner ℂ z (inclusion I g η c d hc hd v)) he.symm).trans
    (hgr.trans ((congrArg (inner ℂ (inclusion I g η c d hc hd w)) hv).trans (inner_zero_right _)))

end IndexTheory.Index.RoughH1GaugeCommutator4
