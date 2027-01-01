import Continuation.DiracH3Evaluation.HermitianGlobalSup
import Continuation.DiracH3Operator.HermitianExtension

/-! Actual fiber evaluation on the unchanged original H3 completion in dimension four. -/
noncomputable section
namespace IndexTheory.Index.HermitianH3Evaluation
open Bundle MeasureTheory Set
open HermitianSectionL2 HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology IndexTheory.Index.ComplexSmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]

section FiniteCharts
variable [T2Space M] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) := Spin4.volumeFinite g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := Spin4.volumeOpenPositive g
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

private local instance h3NormedAddCommGroup :
    NormedAddCommGroup (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) :=
  inferInstance

private local instance h3SeminormedAddCommGroup :
    SeminormedAddCommGroup (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) :=
  (h3NormedAddCommGroup (F := F) (V := V) I g ρ a b ha hb).toSeminormedAddCommGroup

private local instance h3BoundedSMul :
    IsBoundedSMul ℂ (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) := by
  apply IsBoundedSMul.of_norm_smul_le
  intro c x
  exact (HermitianSectionH3.originalNormedSpace (F := F) (V := V)
    I g ρ a b ha hb).norm_smul_le c x

/-- Algebraic evaluation of the original smooth section in its original fiber. -/
def smoothEvaluation (x : M) :
    SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ] V x where
  toFun s := toSection I (riemannianVolumeMeasure I M g) s x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extend actual smooth point evaluation through the original dense H3 embedding. -/
def evaluationH3 [∀ x, CompleteSpace (V x)] (x : M) :
    HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb →L[ℂ] V x := by
  let : NormedSpace ℂ (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) :=
    HermitianSectionH3.originalNormedSpace (F := F) (V := V) I g ρ a b ha hb
  exact (smoothEvaluation (F := F) (V := V) I g x).extendOfNorm
    (HermitianSectionH3.smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb)

/-- In dimension four, evaluation recovers the exact original smooth value. -/
theorem evaluationH3_smooth [FiniteDimensional ℝ F] [∀ x, CompleteSpace (V x)]
    (hd : Module.finrank ℝ E = 4)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) (x : M) :
    evaluationH3 (F := F) (V := V) I g ρ a b ha hb x
      (HermitianSectionH3.smoothEmbeddingH3 I g ρ a b ha hb s) =
      toSection I (riemannianVolumeMeasure I M g) s x := by
  let : NormedSpace ℂ (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) :=
    HermitianSectionH3.originalNormedSpace (F := F) (V := V) I g ρ a b ha hb
  refine (HermitianH3DefiningSup.exists_global_sup_le_H3
    (F := F) (V := V) I g ρ a b ha hb hd).elim ?_
  intro K hK
  exact LinearMap.extendOfNorm_eq
    (f := smoothEvaluation (F := F) (V := V) I g x)
    (HermitianSectionH3.denseRange_smoothEmbeddingH3 (F := F) (V := V)
      I g ρ a b ha hb) ⟨K, fun s => hK.2 s x⟩ s

/-- A single original-norm bound holds before every evaluation point. -/
theorem evaluationH3_uniform [FiniteDimensional ℝ F] [∀ x, CompleteSpace (V x)]
    (hd : Module.finrank ℝ E = 4) :
    let _ : NormedSpace ℂ (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) :=
      HermitianSectionH3.originalNormedSpace (F := F) (V := V) I g ρ a b ha hb
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
      ‖evaluationH3 (F := F) (V := V) I g ρ a b ha hb x‖ ≤ K := by
  let : NormedSpace ℂ (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) :=
    HermitianSectionH3.originalNormedSpace (F := F) (V := V) I g ρ a b ha hb
  refine (HermitianH3DefiningSup.exists_global_sup_le_H3
    (F := F) (V := V) I g ρ a b ha hb hd).elim ?_
  intro K hK
  refine ⟨K, hK.1, ?_⟩
  intro x
  exact LinearMap.opNorm_extendOfNorm_le
    (f := smoothEvaluation (F := F) (V := V) I g x)
    (HermitianSectionH3.denseRange_smoothEmbeddingH3 (F := F) (V := V)
      I g ρ a b ha hb) hK.1 (fun s => hK.2 s x)

end FiniteCharts
end IndexTheory.Index.HermitianH3Evaluation
