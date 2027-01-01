import IndexTheory.Index.HermitianSectionH5
import IndexTheory.Index.SpinorReferenceFifthJetBound4
import Mathlib.Tactic.Linter
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SmoothH5Assembly

open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH4 HermitianSectionH5
open HermitianScalarMultiplier ChartTestReconstruction LocalizedReconstruction
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
private theorem le_add_sum_of_sq {κ : Type*} [Fintype κ]
    (x y : ℝ) (z : κ → ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : ∀ i, 0 ≤ z i) (hsq : x^2 = y^2 + ∑ i, (z i)^2) :
    x ≤ y + ∑ i, z i := by
  classical
  have hs : 0 ≤ ∑ i, z i := Finset.sum_nonneg fun i _ => hz i
  have hss := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun i _ => hz i)
  apply (sq_le_sq₀ hx (add_nonneg hy hs)).mp
  nlinarith only [hsq,hss,mul_nonneg hy hs]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [SecondCountableTopology F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))


variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- The genuine minimal H5 graph norm is bounded by its literal OLD H4
component and the unaveraged sum of all ordered fifth coordinate derivatives. -/
theorem smoothEmbeddingH5_norm_le_H4_add_fifthJets
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb s‖ ≤
      ‖HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb s‖ +
        ∑ ji : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))))),
          ‖fifthDerivativeL2Linear I (a ji.1) (b ji.1) (ρ ji.1).contMDiff
            (ha ji.1) (hb ji.1) (EuclideanSpace.single ji.2.1 1)
            (EuclideanSpace.single ji.2.2.1 1) (EuclideanSpace.single ji.2.2.2.1 1) (EuclideanSpace.single ji.2.2.2.2.1 1) (EuclideanSpace.single ji.2.2.2.2.2 1) (toSection I _ s)‖ := by
  classical
  have hsq := HermitianSectionH5.smoothEmbeddingH5_norm_sq (F := F) (V := V) I g ρ a b ha hb s
  exact le_add_sum_of_sq
    ‖smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb s‖
    ‖HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb s‖
    (fun ji => ‖(HermitianSectionH5.graphMap (F := F) (V := V) I g ρ a b ha hb s).snd ji‖)
    (norm_nonneg _) (norm_nonneg _) (fun _ => norm_nonneg _) hsq
end IndexTheory.Index.SmoothH5Assembly
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.SmoothH5Peetre4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionH3 HermitianSectionH4 HermitianSectionH5
open FirstJetLift FirstJetBounds4 FirstJetH2Image4 BundleDiracComposition4 WeakDirac4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M)) (C.baseSet i))
  {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : ∀ x, IsScalarTower ℝ ℂ (C.positiveCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ positiveSpinors)
private local instance : ∀ x, IsScalarTower ℝ ℂ (C.negativeCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ negativeSpinors)

private theorem graph_sum_bound {x h d sum B : ℝ}
    (hs : sum ≤ B*(h+d)) (hg : x ≤ h+sum) (hd : 0 ≤ d) :
    x ≤ (1+B)*(h+d) := by nlinarith only [hs,hg,hd]

set_option backward.isDefEq.respectTransparency false in
theorem simultaneous_reference_smooth_H5_le_H4_graph :
    let A := geometricForms g q hm hq
    let R := geometricForms_regularity g q hm hq
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤ B *
          (‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤ B *
          (‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) := by
  classical
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  let pO : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let nO : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  let pN : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let nN : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  change ∃ B : ℝ, 0 ≤ B ∧
    (∀ s : PositiveSmoothL2 C g, pO s ≤ B*(pN s+nN (positiveTestOperator A g q hm R s))) ∧
    (∀ s : NegativeSmoothL2 C g, nO s ≤ B*(nN s+pN (negativeTestOperator A g q hm R s)))
  have each (ji : J × (Fin (Module.finrank ℝ E4) × (Fin (Module.finrank ℝ E4) × (Fin (Module.finrank ℝ E4) × (Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4)))))) :
      ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖fifthDerivativeL2Linear I (a ji.1) (b ji.1) (ρ ji.1).contMDiff (ha ji.1) (hb ji.1)
          (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2.1 1)
          (EuclideanSpace.single ji.2.2.2.1 1) (EuclideanSpace.single ji.2.2.2.2.1 1) (EuclideanSpace.single ji.2.2.2.2.2 1) (toSection I _ s)‖ ≤ B*(pN s+nN (positiveTestOperator A g q hm R s))) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖fifthDerivativeL2Linear I (a ji.1) (b ji.1) (ρ ji.1).contMDiff (ha ji.1) (hb ji.1)
          (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2.1 1)
          (EuclideanSpace.single ji.2.2.2.1 1) (EuclideanSpace.single ji.2.2.2.2.1 1) (EuclideanSpace.single ji.2.2.2.2.2 1) (toSection I _ s)‖ ≤ B*(nN s+pN (negativeTestOperator A g q hm R s))) :=
    ReferenceFifthJetBound4.exists_reference_fifthJet_bound (C := C) g q hm hq ρ a b ha hb
      (a ji.1) (b ji.1) ⟨ρ ji.1,(ρ ji.1).contMDiff⟩ (ha ji.1) (hb ji.1)
      (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2.1 1) (EuclideanSpace.single ji.2.2.2.1 1) (EuclideanSpace.single ji.2.2.2.2.1 1) (EuclideanSpace.single ji.2.2.2.2.2 1)
  choose B hB hp hn using each
  have hsumB : 0 ≤ ∑ ji, B ji := Finset.sum_nonneg fun ji _ => hB ji
  refine ⟨1 + ∑ ji, B ji,add_nonneg zero_le_one hsumB,?_,?_⟩
  · intro s
    have hs := Finset.sum_le_sum (fun ji (_ : ji ∈ Finset.univ) => hp ji s)
    rw [← Finset.sum_mul] at hs
    have hg := SmoothH5Assembly.smoothEmbeddingH5_norm_le_H4_add_fifthJets (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s
    have hD := norm_nonneg (smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      (positiveTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) s))
    exact graph_sum_bound hs hg hD
  · intro s
    have hs := Finset.sum_le_sum (fun ji (_ : ji ∈ Finset.univ) => hn ji s)
    rw [← Finset.sum_mul] at hs
    have hg := SmoothH5Assembly.smoothEmbeddingH5_norm_le_H4_add_fifthJets (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s
    have hD := norm_nonneg (smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
      (negativeTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) s))
    exact graph_sum_bound hs hg hD

private theorem improve_peetre_constant {x h n d e B P : ℝ}
    (hx : x ≤ B * (h + d)) (hh : h ≤ P * (n + e)) (he : e ≤ d)
    (hB : 0 ≤ B) (hP : 0 ≤ P) (hn : 0 ≤ n) :
    x ≤ (B * (P + 1)) * (n + d) := by
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hP)
  have hs : h + d ≤ (P + 1) * (n + d) := by nlinarith only [hh',hn]
  exact hx.trans ((mul_le_mul_of_nonneg_left hs hB).trans_eq (mul_assoc _ _ _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Reference smooth H5 Peetre on the actual minimal H5, original H4 and
original L2 carriers. ONE constant works for both original chiral sections;
no desired higher estimate, H5 upper bound or weak realization is supplied. -/
theorem simultaneous_reference_smooth_H5_Peetre :
    let A := geometricForms g q hm hq
    let R := geometricForms_regularity g q hm hq
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤ B *
          (‖positiveSmoothEmbedding C g s‖ +
            ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤ B *
          (‖negativeSmoothEmbedding C g s‖ +
            ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  let pO : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let nO : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  let pN : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let nN : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  change ∃ B : ℝ, 0 ≤ B ∧
    (∀ s : PositiveSmoothL2 C g, pO s ≤ B*(‖positiveSmoothEmbedding C g s‖+nN (positiveTestOperator A g q hm R s))) ∧
    (∀ s : NegativeSmoothL2 C g, nO s ≤ B*(‖negativeSmoothEmbedding C g s‖+pN (negativeTestOperator A g q hm R s)))
  have lower := SmoothH4Peetre4.simultaneous_reference_smooth_H4_Peetre (I := I) (M := M) (C := C) g q hm hq ρ a b ha hb
  obtain ⟨P,hP,hpp,hnp⟩ := lower
  have graph := simultaneous_reference_smooth_H5_le_H4_graph (C := C) g q hm hq ρ a b ha hb
  obtain ⟨B,hB,hp,hn⟩ := graph
  refine ⟨B * (P + 1),mul_nonneg hB (add_nonneg hP zero_le_one),?_,?_⟩
  · intro s
    exact improve_peetre_constant (hp s) (hpp s)
      (HermitianSectionH4.toH3_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb _)) hB hP (norm_nonneg _)
  · intro s
    exact improve_peetre_constant (hn s) (hnp s)
      (HermitianSectionH4.toH3_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb _)) hB hP (norm_nonneg _)

end IndexTheory.Index.Spin4.SmoothH5Peetre4

#lint- only unusedArguments simpNF synTaut
