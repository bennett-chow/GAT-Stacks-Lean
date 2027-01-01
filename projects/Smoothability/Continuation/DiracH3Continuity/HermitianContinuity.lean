import Continuation.DiracH3Continuity.DenseEvaluationContinuity
import Continuation.DiracH3Evaluation.EvaluationNorm

/-! Continuity of original completed H3 sections in the actual bundle topology. -/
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

/-- Every original H3 element evaluates to a continuous section of the original bundle. -/
theorem continuous_evaluationH3 [FiniteDimensional ℝ F] [∀ x, CompleteSpace (V x)]
    (hd : Module.finrank ℝ E = 4)
    (w : HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) :
    Continuous (fun x => TotalSpace.mk' F x
      (evaluationH3 (F := F) (V := V) I g ρ a b ha hb x w)) := by
  let : NormedSpace ℂ (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) :=
    HermitianSectionH3.originalNormedSpace (F := F) (V := V) I g ρ a b ha hb
  refine (evaluationH3_uniform (F := F) (V := V) I g ρ a b ha hb hd).elim ?_
  intro A hA
  apply DenseEvaluationContinuity.continuous_of_dense_evaluation
    (HermitianSectionH3.smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb)
    (HermitianSectionH3.denseRange_smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb)
    (evaluationH3 (F := F) (V := V) I g ρ a b ha hb) A
    (fun x v => (evaluationH3 (F := F) (V := V) I g ρ a b ha hb x).le_of_opNorm_le (hA.2 x) v)
  intro ψ
  simp_rw [evaluationH3_smooth (F := F) (V := V) I g ρ a b ha hb hd]
  exact (toSection I (riemannianVolumeMeasure I M g) ψ).contMDiff.continuous

/-- Pairing any two completed original H3 sections gives a continuous scalar function. -/
theorem continuous_inner_evaluationH3 [FiniteDimensional ℝ F] [∀ x, CompleteSpace (V x)]
    (hd : Module.finrank ℝ E = 4)
    (v w : HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) :
    Continuous (fun x => inner ℂ
      (evaluationH3 (F := F) (V := V) I g ρ a b ha hb x v)
      (evaluationH3 (F := F) (V := V) I g ρ a b ha hb x w)) :=
  HermitianSectionL2.continuous_inner_sections
    (continuous_evaluationH3 (F := F) (V := V) I g ρ a b ha hb hd v)
    (continuous_evaluationH3 (F := F) (V := V) I g ρ a b ha hb hd w)

/-- The actual completed fiber norm is continuous in the original base topology. -/
theorem continuous_norm_evaluationH3 [FiniteDimensional ℝ F] [∀ x, CompleteSpace (V x)]
    (hd : Module.finrank ℝ E = 4)
    (w : HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) :
    Continuous (fun x => ‖evaluationH3 (F := F) (V := V) I g ρ a b ha hb x w‖) :=
  HermitianSectionLocalL2.continuous_norm_section
    (continuous_evaluationH3 (F := F) (V := V) I g ρ a b ha hb hd w)

end FiniteCharts
end IndexTheory.Index.HermitianH3Evaluation
