import IndexTheory.Index.HermitianH3DefiningSup
import SpinCIndex.evidence.ProHermitianSobolevAliasesConsumer
import Mathlib.Analysis.Normed.Operator.Extend

/-! Point evaluation on the original Hermitian fourth-order completion.
The uniform bound comes from the published third-order Sobolev estimate. -/

noncomputable section
open Bundle MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open IndexTheory.Index HermitianSectionL2
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex.ProHermitianH4EvaluationConsumer

private theorem norm_comp_le_of_nonexpanding
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (T : Y →L[ℂ] Z) (P : X →L[ℂ] Y) (K : ℝ) (hK : 0 ≤ K)
    (hT : ‖T‖ ≤ K) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) : ‖T.comp P‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro x
  exact (T.le_opNorm (P x)).trans
    ((mul_le_mul_of_nonneg_right hT (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hP x) hK))

private theorem uniform_comp_le_of_nonexpanding
    {α X Y : Type*} {Z : α → Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℂ (Z a)]
    (T : ∀ a, Y →L[ℂ] Z a) (P : X →L[ℂ] Y)
    (hT : ∃ K : ℝ, 0 ≤ K ∧ ∀ a, ‖T a‖ ≤ K)
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a, ‖(T a).comp P‖ ≤ K := by
  rcases hT with ⟨K, hK, hbound⟩
  exact ⟨K, hK, fun a => norm_comp_le_of_nonexpanding (T a) P K hK (hbound a) hP⟩

open ProHermitianSobolevAliasesConsumer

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

/-- Algebraic evaluation of an original smooth section. -/
def smoothEvaluation (x : M) :
    SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ] V x where
  toFun s := toSection I (riemannianVolumeMeasure I M g) s x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extend actual smooth point evaluation to the original third-order completion. -/
def evaluationH3 [∀ x, CompleteSpace (V x)] (x : M) :
    SpaceH3 (F := F) (V := V) I g ρ a b ha hb →L[ℂ] V x :=
  (smoothEvaluation (F := F) (V := V) I g x).extendOfNorm
    (smoothLiftH3 (F := F) (V := V) I g ρ a b ha hb)

/-- Evaluate H4 through its original bounded projection to H3. -/
def evaluationH4 [∀ x, CompleteSpace (V x)] (x : M) :
    SpaceH4 (F := F) (V := V) I g ρ a b ha hb →L[ℂ] V x :=
  (evaluationH3 (F := F) (V := V) I g ρ a b ha hb x).comp
    (projectionH4 (F := F) (V := V) I g ρ a b ha hb)

/-- The H3 extension agrees with every original smooth point value. -/
theorem evaluationH3_smooth [FiniteDimensional ℝ F] [∀ x, CompleteSpace (V x)] (hd : Module.finrank ℝ E = 4)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) (x : M) :
    evaluationH3 (F := F) (V := V) I g ρ a b ha hb x
      (smoothLiftH3 I g ρ a b ha hb s) =
      toSection I (riemannianVolumeMeasure I M g) s x := by
  have hs := HermitianH3DefiningSup.exists_global_sup_le_H3
    (F := F) (V := V) I g ρ a b ha hb hd
  rcases hs with ⟨K, _, hK⟩
  exact LinearMap.extendOfNorm_eq
    (denseRange_smoothLiftH3
      (F := F) (V := V) I g ρ a b ha hb) ⟨K, fun s => hK s x⟩ s

/-- One bound controls every original H3 point evaluation. -/
theorem evaluationH3_uniform [FiniteDimensional ℝ F] [∀ x, CompleteSpace (V x)] (hd : Module.finrank ℝ E = 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
      ‖evaluationH3 (F := F) (V := V) I g ρ a b ha hb x‖ ≤ K := by
  have hs := HermitianH3DefiningSup.exists_global_sup_le_H3
    (F := F) (V := V) I g ρ a b ha hb hd
  rcases hs with ⟨K, hK, hbound⟩
  exact ⟨K, hK, fun x => LinearMap.opNorm_extendOfNorm_le
    (denseRange_smoothLiftH3
      (F := F) (V := V) I g ρ a b ha hb) hK (fun s => hbound s x)⟩

/-- The H4 extension agrees with every original smooth point value. -/
theorem evaluationH4_smooth [FiniteDimensional ℝ F] [∀ x, CompleteSpace (V x)] (hd : Module.finrank ℝ E = 4)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) (x : M) :
    evaluationH4 (F := F) (V := V) I g ρ a b ha hb x
      (smoothLiftH4 I g ρ a b ha hb s) =
      toSection I (riemannianVolumeMeasure I M g) s x := by
  exact evaluationH3_smooth (F := F) (V := V) I g ρ a b ha hb hd s x

/-- The same constant bounds H4 evaluation uniformly before the base point. -/
theorem evaluationH4_uniform [FiniteDimensional ℝ F] [∀ x, CompleteSpace (V x)]
    (hd : Module.finrank ℝ E = 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
      ‖evaluationH4 (F := F) (V := V) I g ρ a b ha hb x‖ ≤ K := by
  exact uniform_comp_le_of_nonexpanding
    (fun x => evaluationH3 (F := F) (V := V) I g ρ a b ha hb x)
    (projectionH4 (F := F) (V := V) I g ρ a b ha hb)
    (evaluationH3_uniform (F := F) (V := V) I g ρ a b ha hb hd)
    (projectionH4_norm_le (F := F) (V := V) I g ρ a b ha hb)

end IndexTheory.SpinCIndex.ProHermitianH4EvaluationConsumer
