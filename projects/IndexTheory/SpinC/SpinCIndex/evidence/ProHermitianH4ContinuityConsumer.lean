import SpinCIndex.evidence.ProHermitianH4EvaluationConsumer
import SpinCIndex.evidence.ProUnitaryEvaluationContinuityConsumer
import IndexTheory.Index.HermitianSectionLocalL2

/-! The original completed H4 evaluations define continuous sections in the
original total spinor-bundle topology. No smooth eigenvector is required. -/

noncomputable section
open Bundle MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open IndexTheory.Index HermitianSectionL2
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProHermitianH4ContinuityConsumer
open ProHermitianSobolevAliasesConsumer ProHermitianH4EvaluationConsumer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [CompactSpace M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]

private local instance cached0 : MeasurableSpace M := borel M
private local instance cached1 : BorelSpace M := ⟨rfl⟩

variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

/-- Every original H4 evaluation section is continuous in the original bundle. -/
theorem evaluationH4_continuous [FiniteDimensional ℝ F] [∀ x, CompleteSpace (V x)]
    (hd : Module.finrank ℝ E = 4)
    (w : SpaceH4 (F := F) (V := V) I g ρ a b ha hb) :
    Continuous (fun x => TotalSpace.mk' F x
      (evaluationH4 (F := F) (V := V) I g ρ a b ha hb x w)) := by
  obtain ⟨A, _, hev⟩ := evaluationH4_uniform (F := F) (V := V) I g ρ a b ha hb hd
  apply ProUnitaryEvaluationContinuityConsumer.continuous_section_of_dense_evaluation
    (smoothLiftH4 (F := F) (V := V) I g ρ a b ha hb)
    (denseRange_smoothLiftH4 (F := F) (V := V) I g ρ a b ha hb)
    (evaluationH4 (F := F) (V := V) I g ρ a b ha hb) A hev
  intro s
  simp_rw [evaluationH4_smooth (F := F) (V := V) I g ρ a b ha hb hd]
  exact (toSection I (riemannianVolumeMeasure I M g) s).contMDiff.continuous

#check @evaluationH4_continuous
#print axioms evaluationH4_continuous

end IndexTheory.SpinCIndex.ProHermitianH4ContinuityConsumer
