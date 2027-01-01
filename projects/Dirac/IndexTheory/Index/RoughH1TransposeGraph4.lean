import IndexTheory.Index.RoughH1DiracFamily4
import IndexTheory.Index.RoughVariationL2Adjoint4
import IndexTheory.Index.SpinorReferenceGraphApproximation4
import IndexTheory.Index.CompactPerturbationFredholm
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
private theorem pairing_shift {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (u : E) (v : F) (r s : E) (t f : F)
    (h : inner ℂ s u = inner ℂ v t) :
    inner ℂ (r+s) u = inner ℂ v f ↔ inner ℂ r u = inner ℂ v (f-t) := by
  rw [inner_add_left,h,inner_sub_right]
  constructor <;> intro he <;> linear_combination he
namespace IndexTheory.Index.RoughH1TransposeGraph4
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
open Spin4.WeakDirac4 IndexTheory.Index.RoughVariationL2Adjoint4
/-- Actual triangular graph shift by the unique completed coefficient operator. -/
def positiveGraphShift (β : realH3Subspace Q ρ a b ha hb) :
    (PositiveL2Space C g × NegativeL2Space C g) →L[ℂ] (PositiveL2Space C g × NegativeL2Space C g) :=
  (ContinuousLinearMap.fst ℂ _ _).prod
    (ContinuousLinearMap.snd ℂ _ _ - (positiveVariationH3 Q ρ a b ha hb q hm hq β).comp (ContinuousLinearMap.fst ℂ _ _))

/-- The closed completed-coefficient weak relation, subsequently identified with
all actual original smooth transpose tests. No maximal-domain equality is assumed. -/
def positiveTransposeGraph (β : realH3Subspace Q ρ a b ha hb) :
    Submodule ℂ (PositiveL2Space C g × NegativeL2Space C g) :=
  (plusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)).comap (positiveGraphShift Q ρ a b ha hb q hm hq β).toLinearMap

theorem mem_positiveTransposeGraph_reference (β : realH3Subspace Q ρ a b ha hb)
    (u : PositiveL2Space C g) (f : NegativeL2Space C g) :
    (u,f) ∈ positiveTransposeGraph Q ρ a b ha hb q hm hq β ↔
      (u,f - positiveVariationH3 Q ρ a b ha hb q hm hq β u) ∈ plusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) := Iff.rfl

/-- The SAME original smooth transpose tests for the actual completed coefficient family. -/
theorem mem_positiveTransposeGraph_tests (β : realH3Subspace Q ρ a b ha hb)
    (u : PositiveL2Space C g) (f : NegativeL2Space C g) :
    (u,f) ∈ positiveTransposeGraph Q ρ a b ha hb q hm hq β ↔
      ∀ φ : NegativeSmoothL2 C g,
        inner ℂ (positiveSmoothEmbedding C g (negativeTestOperator
          (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) φ) +
          negativeVariationH3 Q ρ a b ha hb q hm hq β (negativeSmoothEmbedding C g φ)) u =
          inner ℂ (negativeSmoothEmbedding C g φ) f := by
  refine (mem_positiveTransposeGraph_reference Q ρ a b ha hb q hm hq β u f).trans ?_
  refine (mem_plusTransposeGraph (geometricForms g q hm hq) g q hm
    (geometricForms_regularity g q hm hq) u (f - positiveVariationH3 Q ρ a b ha hb q hm hq β u)).trans ?_
  apply forall_congr'
  intro φ
  exact (pairing_shift u (negativeSmoothEmbedding C g φ) _ _ _ f (negativeVariationH3_inner Q ρ a b ha hb q hm hq β u (negativeSmoothEmbedding C g φ))).symm

theorem isClosed_positiveTransposeGraph (β : realH3Subspace Q ρ a b ha hb) :
    IsClosed (positiveTransposeGraph Q ρ a b ha hb q hm hq β : Set (PositiveL2Space C g × NegativeL2Space C g)) :=
  (isClosed_plusTransposeGraph (geometricForms g q hm hq) g q hm
    (geometricForms_regularity g q hm hq)).preimage (positiveGraphShift Q ρ a b ha hb q hm hq β).continuous

/-- Exact original H1 domain for the completed coefficient test relation. -/
theorem mem_positiveTransposeGraph_iff_H1 (β : realH3Subspace Q ρ a b ha hb)
    (u : PositiveL2Space C g) (f : NegativeL2Space C g) :
    (u,f) ∈ positiveTransposeGraph Q ρ a b ha hb q hm hq β ↔
      ∃ v : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd,
        inclusion I g η c d hc hd v = u ∧
          RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β v = f := by
  refine (mem_positiveTransposeGraph_reference Q ρ a b ha hb q hm hq β u f).trans ?_
  refine (Spin4.ReferenceH1Domain4.mem_positive_reference_graph_iff_H1
    g q hm hq η c d hc hd u (f - positiveVariationH3 Q ρ a b ha hb q hm hq β u)).trans ?_
  constructor
  · rintro ⟨v,hv,hD⟩
    refine ⟨v,hv,?_⟩
    change Spin4.H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) η c d hc hd v +
        positiveVariationH3 Q ρ a b ha hb q hm hq β (inclusion I g η c d hc hd v) = f
    exact (congrArg₂ (· + ·) hD (congrArg (positiveVariationH3 Q ρ a b ha hb q hm hq β) hv)).trans (sub_add_cancel _ _)
  · rintro ⟨v,hv,hD⟩
    refine ⟨v,hv,?_⟩
    change Spin4.H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) η c d hc hd v +
        positiveVariationH3 Q ρ a b ha hb q hm hq β (inclusion I g η c d hc hd v) = f at hD
    apply eq_sub_iff_add_eq.mpr
    exact (congrArg (fun z => Spin4.H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq)
      g q hm (geometricForms_regularity g q hm hq) η c d hc hd v +
        positiveVariationH3 Q ρ a b ha hb q hm hq β z) hv.symm).trans hD

/-- Actual triangular graph shift by the unique completed coefficient operator. -/
def negativeGraphShift (β : realH3Subspace Q ρ a b ha hb) :
    (NegativeL2Space C g × PositiveL2Space C g) →L[ℂ] (NegativeL2Space C g × PositiveL2Space C g) :=
  (ContinuousLinearMap.fst ℂ _ _).prod
    (ContinuousLinearMap.snd ℂ _ _ - (negativeVariationH3 Q ρ a b ha hb q hm hq β).comp (ContinuousLinearMap.fst ℂ _ _))

/-- The closed completed-coefficient weak relation, subsequently identified with
all actual original smooth transpose tests. No maximal-domain equality is assumed. -/
def negativeTransposeGraph (β : realH3Subspace Q ρ a b ha hb) :
    Submodule ℂ (NegativeL2Space C g × PositiveL2Space C g) :=
  (minusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)).comap (negativeGraphShift Q ρ a b ha hb q hm hq β).toLinearMap

theorem mem_negativeTransposeGraph_reference (β : realH3Subspace Q ρ a b ha hb)
    (u : NegativeL2Space C g) (f : PositiveL2Space C g) :
    (u,f) ∈ negativeTransposeGraph Q ρ a b ha hb q hm hq β ↔
      (u,f - negativeVariationH3 Q ρ a b ha hb q hm hq β u) ∈ minusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) := Iff.rfl

/-- The SAME original smooth transpose tests for the actual completed coefficient family. -/
theorem mem_negativeTransposeGraph_tests (β : realH3Subspace Q ρ a b ha hb)
    (u : NegativeL2Space C g) (f : PositiveL2Space C g) :
    (u,f) ∈ negativeTransposeGraph Q ρ a b ha hb q hm hq β ↔
      ∀ φ : PositiveSmoothL2 C g,
        inner ℂ (negativeSmoothEmbedding C g (positiveTestOperator
          (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) φ) +
          positiveVariationH3 Q ρ a b ha hb q hm hq β (positiveSmoothEmbedding C g φ)) u =
          inner ℂ (positiveSmoothEmbedding C g φ) f := by
  refine (mem_negativeTransposeGraph_reference Q ρ a b ha hb q hm hq β u f).trans ?_
  refine (mem_minusTransposeGraph (geometricForms g q hm hq) g q hm
    (geometricForms_regularity g q hm hq) u (f - negativeVariationH3 Q ρ a b ha hb q hm hq β u)).trans ?_
  apply forall_congr'
  intro φ
  exact (pairing_shift u (positiveSmoothEmbedding C g φ) _ _ _ f (variationH3_inner Q ρ a b ha hb q hm hq β (positiveSmoothEmbedding C g φ) u)).symm

theorem isClosed_negativeTransposeGraph (β : realH3Subspace Q ρ a b ha hb) :
    IsClosed (negativeTransposeGraph Q ρ a b ha hb q hm hq β : Set (NegativeL2Space C g × PositiveL2Space C g)) :=
  (isClosed_minusTransposeGraph (geometricForms g q hm hq) g q hm
    (geometricForms_regularity g q hm hq)).preimage (negativeGraphShift Q ρ a b ha hb q hm hq β).continuous

/-- Exact original H1 domain for the completed coefficient test relation. -/
theorem mem_negativeTransposeGraph_iff_H1 (β : realH3Subspace Q ρ a b ha hb)
    (u : NegativeL2Space C g) (f : PositiveL2Space C g) :
    (u,f) ∈ negativeTransposeGraph Q ρ a b ha hb q hm hq β ↔
      ∃ v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd,
        inclusion I g η c d hc hd v = u ∧
          RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β v = f := by
  refine (mem_negativeTransposeGraph_reference Q ρ a b ha hb q hm hq β u f).trans ?_
  refine (Spin4.ReferenceH1Domain4.mem_negative_reference_graph_iff_H1
    g q hm hq η c d hc hd u (f - negativeVariationH3 Q ρ a b ha hb q hm hq β u)).trans ?_
  constructor
  · rintro ⟨v,hv,hD⟩
    refine ⟨v,hv,?_⟩
    change Spin4.H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) η c d hc hd v +
        negativeVariationH3 Q ρ a b ha hb q hm hq β (inclusion I g η c d hc hd v) = f
    exact (congrArg₂ (· + ·) hD (congrArg (negativeVariationH3 Q ρ a b ha hb q hm hq β) hv)).trans (sub_add_cancel _ _)
  · rintro ⟨v,hv,hD⟩
    refine ⟨v,hv,?_⟩
    change Spin4.H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) η c d hc hd v +
        negativeVariationH3 Q ρ a b ha hb q hm hq β (inclusion I g η c d hc hd v) = f at hD
    apply eq_sub_iff_add_eq.mpr
    exact (congrArg (fun z => Spin4.H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq)
      g q hm (geometricForms_regularity g q hm hq) η c d hc hd v +
        negativeVariationH3 Q ρ a b ha hb q hm hq β z) hv.symm).trans hD

/-- On original smooth coefficients the completed test graph is exactly the
previously constructed genuine perturbed transpose graph. -/
theorem positiveTransposeGraph_smooth_coefficient
    (β : SmoothRealOneForm (I := I) (M := M)) :
    positiveTransposeGraph Q ρ a b ha hb q hm hq (realSmoothH3 Q ρ a b ha hb β) =
      plusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) := by
  apply Submodule.ext
  rintro ⟨u,f⟩
  refine (mem_positiveTransposeGraph_reference Q ρ a b ha hb q hm hq
    (realSmoothH3 Q ρ a b ha hb β) u f).trans ?_
  have he := positiveVariationH3_smooth Q ρ a b ha hb q hm hq β
  rw [he]
  exact (Spin4.PerturbedH1Domain4.mem_perturbed_plus_iff_reference g q hm hq β u f).symm

/-- On original smooth coefficients the completed test graph is exactly the
previously constructed genuine perturbed transpose graph. -/
theorem negativeTransposeGraph_smooth_coefficient
    (β : SmoothRealOneForm (I := I) (M := M)) :
    negativeTransposeGraph Q ρ a b ha hb q hm hq (realSmoothH3 Q ρ a b ha hb β) =
      minusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) := by
  apply Submodule.ext
  rintro ⟨u,f⟩
  refine (mem_negativeTransposeGraph_reference Q ρ a b ha hb q hm hq
    (realSmoothH3 Q ρ a b ha hb β) u f).trans ?_
  have he := negativeVariationH3_smooth Q ρ a b ha hb q hm hq β
  rw [he]
  exact (Spin4.PerturbedH1Domain4.mem_perturbed_minus_iff_reference g q hm hq β u f).symm

end IndexTheory.Index.RoughH1TransposeGraph4
