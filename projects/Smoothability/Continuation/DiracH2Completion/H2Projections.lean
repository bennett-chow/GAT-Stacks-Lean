import Continuation.DiracSmoothH2.H2Core

/-! Selected literal original H2 projections and smooth identities.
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

/-- Bounded projection to the unchanged first-order completion. -/
def toH1 : H2 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
    HermitianSectionH1.H1 I g ρ a b ha hb :=
  (WithLp.fstL 2 ℂ _ _).comp (h2Submodule I g ρ a b ha hb).subtypeL

/-- Projection to the original Hermitian L2 completion, through the existing H1. -/
def inclusion : H2 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
    L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) :=
  (HermitianSectionH1.inclusion I g ρ a b ha hb).comp (toH1 I g ρ a b ha hb)

/-- Every ordered second derivative is a bounded coordinate on H2. -/
def secondJetCoordinate (j : J) (i k : Fin (Module.finrank ℝ E)) :
    H2 (F := F) (V := V) I g ρ a b ha hb →L[ℂ] Lp F 2 (volume : Measure EuStd) :=
  (PiLp.proj 2 (fun _ : J × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) =>
      Lp F 2 (volume : Measure EuStd)) (j,i,k)).comp
    ((WithLp.sndL 2 ℂ _ _).comp (h2Submodule I g ρ a b ha hb).subtypeL)

omit [SecondCountableTopology F] in
theorem toH1_smoothEmbedding (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    toH1 I g ρ a b ha hb (smoothEmbeddingH2 I g ρ a b ha hb s) =
      HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb s := rfl

omit [SecondCountableTopology F] in
theorem inclusion_smoothEmbedding
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    inclusion I g ρ a b ha hb (smoothEmbeddingH2 I g ρ a b ha hb s) =
      smoothEmbedding I (riemannianVolumeMeasure I M g) s := rfl

omit [SecondCountableTopology F] in
theorem secondJetCoordinate_smoothEmbedding
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J) (i k : Fin (Module.finrank ℝ E)) :
    secondJetCoordinate I g ρ a b ha hb j i k (smoothEmbeddingH2 I g ρ a b ha hb s) =
      secondDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (toSection I _ s) := rfl

omit [SecondCountableTopology F] in
theorem smoothEmbeddingH2_injective :
    Function.Injective (smoothEmbeddingH2 (F := F) (V := V) I g ρ a b ha hb) := by
  intro s t h
  apply (smoothEmbedding I (riemannianVolumeMeasure I M g)).injective
  exact congrArg (inclusion I g ρ a b ha hb) h

omit [SecondCountableTopology F] in
theorem toH1_norm_le (x : H2 (F := F) (V := V) I g ρ a b ha hb) :
    ‖toH1 I g ρ a b ha hb x‖ ≤ ‖x‖ := WithLp.norm_fst_le _ x.val

omit [SecondCountableTopology F] in
theorem inclusion_norm_le (x : H2 (F := F) (V := V) I g ρ a b ha hb) :
    ‖inclusion I g ρ a b ha hb x‖ ≤ ‖x‖ :=
  (HermitianSectionH1.inclusion_norm_le I g ρ a b ha hb _).trans (toH1_norm_le I g ρ a b ha hb x)

omit [SecondCountableTopology F] in
theorem denseRange_toH1 : DenseRange (toH1 (F := F) (V := V) I g ρ a b ha hb) := by
  apply (HermitianSectionH1.denseRange_smoothEmbeddingH1 (F := F) (V := V) I g ρ a b ha hb).mono
  rintro y ⟨s, rfl⟩
  exact ⟨smoothEmbeddingH2 I g ρ a b ha hb s, rfl⟩

omit [SecondCountableTopology F] in
theorem denseRange_inclusion : DenseRange (inclusion (F := F) (V := V) I g ρ a b ha hb) := by
  apply (denseRange_smoothEmbedding (F := F) (V := V) I (riemannianVolumeMeasure I M g)).mono
  rintro y ⟨s, rfl⟩
  exact ⟨smoothEmbeddingH2 I g ρ a b ha hb s, rfl⟩

end FiniteCharts
end IndexTheory.Index.HermitianSectionH2
