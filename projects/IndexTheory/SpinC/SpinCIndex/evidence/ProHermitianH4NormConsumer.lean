import SpinCIndex.evidence.ProHermitianH4EvaluationConsumer
import SpinCIndex.evidence.ProDenseEvaluationNormConsumer
import IndexTheory.Index.HermitianSectionLocalL2

/-! The original L2 norm identity on the actual H4 completion. The uniform
H4 evaluation is already constructed; density now transfers the original
smooth norm law and proves integrability of every completed representative. -/

noncomputable section
open Bundle MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open IndexTheory.Index HermitianSectionL2
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProHermitianH4NormConsumer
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

private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

/-- Every original H4 element has an integrable squared pointwise norm,
whose integral is exactly the squared norm of its ORIGINAL L2 image. -/
theorem evaluationH4_integral_norm [FiniteDimensional ℝ F] [∀ x, CompleteSpace (V x)]
    (hd : Module.finrank ℝ E = 4)
    (w : SpaceH4 (F := F) (V := V) I g ρ a b ha hb) :
    Integrable (fun x => ‖evaluationH4 (F := F) (V := V) I g ρ a b ha hb x w‖ ^ 2)
        (riemannianVolumeMeasure I M g) ∧
      (∫ x, ‖evaluationH4 (F := F) (V := V) I g ρ a b ha hb x w‖ ^ 2
        ∂riemannianVolumeMeasure I M g) =
      ‖inclusionH4 (F := F) (V := V) I g ρ a b ha hb w‖ ^ 2 := by
  have hu := evaluationH4_uniform (F := F) (V := V) I g ρ a b ha hb hd
  rcases hu with ⟨A, hA, hbound⟩
  apply ProDenseEvaluationNormConsumer.integral_norm_sq_of_dense_evaluation
    (riemannianVolumeMeasure I M g)
    (inclusionH4 (F := F) (V := V) I g ρ a b ha hb)
    (smoothLiftH4 (F := F) (V := V) I g ρ a b ha hb)
    (denseRange_smoothLiftH4 (F := F) (V := V) I g ρ a b ha hb)
    (evaluationH4 (F := F) (V := V) I g ρ a b ha hb) A hA hbound
  · intro s
    simp_rw [evaluationH4_smooth (F := F) (V := V) I g ρ a b ha hb hd]
    exact ((HermitianSectionLocalL2.continuous_norm_section
      (toSection I (riemannianVolumeMeasure I M g) s).contMDiff.continuous).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · intro s
    simp_rw [evaluationH4_smooth (F := F) (V := V) I g ρ a b ha hb hd]
    rw [inclusionH4_smooth]
    exact (norm_smoothEmbedding_sq I (riemannianVolumeMeasure I M g) s).symm

#check @evaluationH4_integral_norm
#print axioms evaluationH4_integral_norm

end IndexTheory.SpinCIndex.ProHermitianH4NormConsumer
