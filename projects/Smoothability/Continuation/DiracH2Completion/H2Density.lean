import Continuation.DiracH2Completion.H2Projections
import Continuation.DiracH2Completion.DensityFromSequence

/-! Selected literal original H2 completeness and dense smooth image.
Fixed IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252;
see source-provenance.json for exact ranges. No faithfulness of completed projection is assumed. -/
noncomputable section
namespace IndexTheory.Index.HermitianSectionH2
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

instance h2Complete [CompleteSpace F] : CompleteSpace (H2 (F := F) (V := V) I g ρ a b ha hb) := by
  unfold H2 h2Submodule
  infer_instance

omit [SecondCountableTopology F] in
theorem exists_smooth_sequence (x : H2 (F := F) (V := V) I g ρ a b ha hb) :
    ∃ s : ℕ → SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      Tendsto (fun n => graphMap I g ρ a b ha hb (s n)) atTop (𝓝 x.val) := by
  obtain ⟨w, hw, ht⟩ := mem_closure_iff_seq_limit.mp x.property
  have he : ∀ n, ∃ s, graphMap I g ρ a b ha hb s = w n := hw
  choose s hs using he
  refine ⟨s, ?_⟩
  have heq : (fun n => graphMap I g ρ a b ha hb (s n)) = w := funext hs
  rw [heq]
  exact ht

omit [SecondCountableTopology F] in
theorem denseRange_smoothEmbeddingH2 :
    DenseRange (smoothEmbeddingH2 (F := F) (V := V) I g ρ a b ha hb) :=
  Smoothability.DiracH2Completion.denseRange_of_subtype_sequence
    (smoothEmbeddingH2 I g ρ a b ha hb) (exists_smooth_sequence I g ρ a b ha hb)

end FiniteCharts
end IndexTheory.Index.HermitianSectionH2
