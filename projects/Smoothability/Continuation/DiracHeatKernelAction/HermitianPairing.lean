import Continuation.DiracHeatKernelAction.EvaluationPairing
import Continuation.DiracH3Continuity.HermitianContinuity

/-! Actual original completed H3 pair integrals and integrable fiber norms. -/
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

/-- Original H3 fiber pairings integrate to the unchanged original L2 pairing. -/
theorem evaluationH3_integral_inner [FiniteDimensional ℝ F] [∀ x, CompleteSpace (V x)]
    (hd : Module.finrank ℝ E = 4)
    (v w : HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) :
    Integrable (fun x => inner ℂ
      (evaluationH3 (F := F) (V := V) I g ρ a b ha hb x v)
      (evaluationH3 (F := F) (V := V) I g ρ a b ha hb x w))
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, inner ℂ (evaluationH3 (F := F) (V := V) I g ρ a b ha hb x v)
      (evaluationH3 (F := F) (V := V) I g ρ a b ha hb x w)
      ∂riemannianVolumeMeasure I M g) =
      inner ℂ (HermitianSectionH3.inclusion (F := F) (V := V) I g ρ a b ha hb v)
        (HermitianSectionH3.inclusion (F := F) (V := V) I g ρ a b ha hb w) :=
  EvaluationPairing.integral_inner_of_integral_norm_sq (riemannianVolumeMeasure I M g)
    (HermitianSectionH3.inclusion (F := F) (V := V) I g ρ a b ha hb)
    (evaluationH3 (F := F) (V := V) I g ρ a b ha hb)
    (fun u => (evaluationH3_integral_norm (F := F) (V := V) I g ρ a b ha hb hd u).1)
    (fun u => (evaluationH3_integral_norm (F := F) (V := V) I g ρ a b ha hb hd u).2) v w

/-- The original completed fiber norm is integrable on the compact original base. -/
theorem integrable_norm_evaluationH3 [FiniteDimensional ℝ F] [∀ x, CompleteSpace (V x)]
    (hd : Module.finrank ℝ E = 4)
    (w : HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) :
    Integrable (fun x => ‖evaluationH3 (F := F) (V := V) I g ρ a b ha hb x w‖)
      (riemannianVolumeMeasure I M g) :=
  (continuous_norm_evaluationH3 (F := F) (V := V)
    I g ρ a b ha hb hd w).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end FiniteCharts
end IndexTheory.Index.HermitianH3Evaluation
