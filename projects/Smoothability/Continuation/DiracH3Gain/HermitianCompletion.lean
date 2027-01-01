import Continuation.DiracH3Completion.H3Faithfulness
import Continuation.DiracH3Gain.AdditiveCompletion

/-! Completion on the original Hermitian H3 graph, before native spinor specialization. -/
noncomputable section
namespace IndexTheory.Index.HermitianSectionH3
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal IndexTheory.Index.ComplexSmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section FiniteCharts
variable [T2Space M] [UnitaryAtlas F V] [SecondCountableTopology F]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  Spin4.volumeFinite g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  Spin4.volumeOpenPositive g
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

private local instance lowerNormedAddCommGroup :
    NormedAddCommGroup (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb) := inferInstance
private local instance lowerNormedSpace :
    NormedSpace ℂ (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb) := by
  unfold HermitianSectionH2.H2 HermitianSectionH2.h2Submodule
  infer_instance


omit [SecondCountableTopology F] in
private theorem completion_smooth_bound {W : Type*} [NormedAddCommGroup W]
    (B : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →+ W)
    (C : ℝ) (φ : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (hbound : ‖smoothEmbeddingH3 I g ρ a b ha hb φ‖ ≤
      C * (‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb φ‖ + ‖B φ‖)) :
    ‖smoothEmbeddingH3 I g ρ a b ha hb φ‖ ≤
      C * (‖B φ‖ + ‖toH2 I g ρ a b ha hb (smoothEmbeddingH3 I g ρ a b ha hb φ)‖) := by
  have hs := toH2_smoothEmbedding (F := F) (V := V) I g ρ a b ha hb φ
  have hsum : ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb φ‖ + ‖B φ‖ =
      ‖B φ‖ + ‖toH2 I g ρ a b ha hb (smoothEmbeddingH3 I g ρ a b ha hb φ)‖ :=
    (add_comm _ _).trans
      (congrArg (fun v : HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb =>
        ‖B φ‖ + ‖v‖) hs.symm)
  exact hbound.trans_eq (congrArg (fun r : ℝ => C * r) hsum)

omit [SecondCountableTopology F] in
/-- A simultaneous smooth graph sequence and a uniform estimate give the unique
lift in the original H3 carrier. The smooth output remains an arbitrary additive map. -/
theorem exists_unique_lift_of_graph_sequence [FiniteDimensional ℝ F] [CompleteSpace F]
    {W : Type*} [NormedAddCommGroup W]
    (B : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →+ W)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ φ, ‖smoothEmbeddingH3 I g ρ a b ha hb φ‖ ≤
      C * (‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb φ‖ + ‖B φ‖))
    (ψ : ℕ → SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (u : HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb) (f : W)
    (hu : Tendsto (fun n => HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb (ψ n))
      atTop (𝓝 u))
    (hf : Tendsto (fun n => B (ψ n)) atTop (𝓝 f)) :
    ∃! v : H3 (F := F) (V := V) I g ρ a b ha hb,
      toH2 I g ρ a b ha hb v = u ∧ ‖v‖ ≤ C * (‖u‖ + ‖f‖) := by
  let : CompleteSpace (H3 (F := F) (V := V) I g ρ a b ha hb) :=
    h3Complete (F := F) (V := V) I g ρ a b ha hb
  apply SmoothGraphCompletionEstimate.exists_unique_additive_lift_norm
    (smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb).toAddMonoidHom
    (toH2 (F := F) (V := V) I g ρ a b ha hb).toAddMonoidHom
    (toH2 I g ρ a b ha hb).continuous (toH2_injective I g ρ a b ha hb)
    B C hC ?_ ψ u f hu hf
  intro φ
  exact completion_smooth_bound (F := F) (V := V) I g ρ a b ha hb B C φ (hbound φ)

end FiniteCharts
end IndexTheory.Index.HermitianSectionH3
