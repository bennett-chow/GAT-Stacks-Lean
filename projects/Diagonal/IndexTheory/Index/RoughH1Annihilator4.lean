import IndexTheory.Index.RoughH1TransposeGraph4
import Mathlib.Analysis.InnerProductSpace.Dual
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
private theorem real_riesz {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (ℓ : F →L[ℝ] ℝ) :
    ∃ z : F, ∀ y, ℓ y = Complex.re (inner ℂ y z) := by
  let : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
  let z := (InnerProductSpace.toDual ℝ F).symm ℓ
  refine ⟨z, fun y => ?_⟩
  calc
    ℓ y = inner ℝ z y := (InnerProductSpace.toDual_symm_apply (x := y) (y := ℓ)).symm
    _ = inner ℝ y z := real_inner_comm _ _
    _ = Complex.re (inner ℂ y z) := rfl

private theorem complex_orthogonal {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (D : E →L[ℂ] F) (ℓ : F →L[ℝ] ℝ)
    (hℓ : ∀ u, ℓ (D u) = 0) (z : F)
    (hz : ∀ y, ℓ y = Complex.re (inner ℂ y z)) :
    ∀ u, inner ℂ (D u) z = 0 := by
  intro u
  apply Complex.ext
  · exact (hz (D u)).symm.trans (hℓ u)
  · have hi := (hz (D (Complex.I • u))).symm.trans (hℓ (Complex.I • u))
    simpa only [map_smul, inner_smul_left, Complex.conj_I, neg_mul,
      Complex.I_mul, Complex.neg_re, neg_neg, Complex.zero_im] using hi

namespace IndexTheory.Index.RoughH1Annihilator4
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

open RoughH1TransposeGraph4
/-- Complex orthogonality to the actual original-H1 range gives an actual opposite H1 zero-mode. -/
theorem exists_negativeH1_of_orthogonal
    (β : realH3Subspace Q ρ a b ha hb) (z : NegativeL2Space C g)
    (hz : ∀ u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd, inner ℂ (RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u) z = 0) :
    ∃ v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd, inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v = z ∧ RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β v = 0 := by
  apply (mem_negativeTransposeGraph_iff_H1 Q ρ a b ha hb q hm hq η c d hc hd β z 0).mp
  apply (mem_negativeTransposeGraph_tests Q ρ a b ha hb q hm hq β z 0).mpr
  intro φ
  have hs : RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β (smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd φ) =
      negativeSmoothEmbedding C g (positiveTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) φ) +
        positiveVariationH3 Q ρ a b ha hb q hm hq β (positiveSmoothEmbedding C g φ) := by
    change Spin4.H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd (smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd φ) +
      positiveVariationH3 Q ρ a b ha hb q hm hq β (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd φ)) = _
    exact congrArg₂ (· + ·)
      (Spin4.H1Dirac4.positiveH1Dirac_smooth C (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) η c d hc hd φ)
      (congrArg (positiveVariationH3 Q ρ a b ha hb q hm hq β)
        (inclusion_smoothEmbedding (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd φ))
  exact ((congrArg (fun y => inner ℂ y z) hs.symm).trans (hz (smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd φ))).trans
    (inner_zero_right _).symm

/-- Every genuine real L2 functional annihilating the actual rough range is represented by an opposite original-H1 kernel. -/
theorem exists_negativeH1_of_real_annihilator
    (β : realH3Subspace Q ρ a b ha hb) (ℓ : NegativeL2Space C g →L[ℝ] ℝ)
    (hℓ : ∀ u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd, ℓ (RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u) = 0) :
    ∃ v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd, RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β v = 0 ∧
      ∀ y, ℓ y = Complex.re (inner ℂ y (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v)) := by
  obtain ⟨z,hz⟩ := real_riesz ℓ
  have horth := complex_orthogonal (RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β) ℓ hℓ z hz
  obtain ⟨v,hv,hD⟩ := exists_negativeH1_of_orthogonal Q ρ a b ha hb q hm hq η c d hc hd β z horth
  refine ⟨v,hD,fun y => ?_⟩
  exact (hz y).trans (congrArg (fun w => Complex.re (inner ℂ y w)) hv.symm)

/-- Complex orthogonality to the actual original-H1 range gives an actual opposite H1 zero-mode. -/
theorem exists_positiveH1_of_orthogonal
    (β : realH3Subspace Q ρ a b ha hb) (z : PositiveL2Space C g)
    (hz : ∀ u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd, inner ℂ (RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u) z = 0) :
    ∃ v : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd, inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v = z ∧ RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β v = 0 := by
  apply (mem_positiveTransposeGraph_iff_H1 Q ρ a b ha hb q hm hq η c d hc hd β z 0).mp
  apply (mem_positiveTransposeGraph_tests Q ρ a b ha hb q hm hq β z 0).mpr
  intro φ
  have hs : RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β (smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd φ) =
      positiveSmoothEmbedding C g (negativeTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) φ) +
        negativeVariationH3 Q ρ a b ha hb q hm hq β (negativeSmoothEmbedding C g φ) := by
    change Spin4.H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd (smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd φ) +
      negativeVariationH3 Q ρ a b ha hb q hm hq β (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd φ)) = _
    exact congrArg₂ (· + ·)
      (Spin4.H1Dirac4.negativeH1Dirac_smooth C (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) η c d hc hd φ)
      (congrArg (negativeVariationH3 Q ρ a b ha hb q hm hq β)
        (inclusion_smoothEmbedding (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd φ))
  exact ((congrArg (fun y => inner ℂ y z) hs.symm).trans (hz (smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd φ))).trans
    (inner_zero_right _).symm

/-- Every genuine real L2 functional annihilating the actual rough range is represented by an opposite original-H1 kernel. -/
theorem exists_positiveH1_of_real_annihilator
    (β : realH3Subspace Q ρ a b ha hb) (ℓ : PositiveL2Space C g →L[ℝ] ℝ)
    (hℓ : ∀ u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd, ℓ (RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u) = 0) :
    ∃ v : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd, RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β v = 0 ∧
      ∀ y, ℓ y = Complex.re (inner ℂ y (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v)) := by
  obtain ⟨z,hz⟩ := real_riesz ℓ
  have horth := complex_orthogonal (RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β) ℓ hℓ z hz
  obtain ⟨v,hv,hD⟩ := exists_positiveH1_of_orthogonal Q ρ a b ha hb q hm hq η c d hc hd β z horth
  refine ⟨v,hD,fun y => ?_⟩
  exact (hz y).trans (congrArg (fun w => Complex.re (inner ℂ y w)) hv.symm)

end IndexTheory.Index.RoughH1Annihilator4
