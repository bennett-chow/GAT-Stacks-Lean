import Continuation.DiracH2Completion.H2CoordinateBounds
import Continuation.DiracH3Completion.H3Projections

/-! Every defining input jet through order three is bounded by its original H3 norm. -/
noncomputable section
namespace IndexTheory.Index.H3JetNorm
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1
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
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  Spin4.volumeFinite g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := Spin4.volumeOpenPositive g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
local notation "dirs" => (fun j : Fin (Module.finrank ℝ E) => EuclideanSpace.single j (1 : ℝ))
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)


/-- The existing H2 norm is literally the first graph factor in H3. -/
theorem smooth_H2_le_H3
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤
      ‖HermitianSectionH3.smoothEmbeddingH3 I g ρ a b ha hb s‖ :=
  HermitianSectionH3.toH2_norm_le (F := F) (V := V) I g ρ a b ha hb
    (HermitianSectionH3.smoothEmbeddingH3 I g ρ a b ha hb s)

/-- The existing H1 norm is a successive original graph factor. -/
theorem smooth_H1_le_H3
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤
      ‖HermitianSectionH3.smoothEmbeddingH3 I g ρ a b ha hb s‖ :=
  (H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hb s).trans (smooth_H2_le_H3 I g ρ a b ha hb s)

/-- An original defining value coordinate is bounded by H3. -/
theorem smooth_value_coordinate_le_H3
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) (j : J) :
    ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s‖ ≤
      ‖HermitianSectionH3.smoothEmbeddingH3 I g ρ a b ha hb s‖ :=
  (HermitianSectionH1.graph_coordinate_norm_le I g ρ a b ha hb s (j,none)).trans
    (smooth_H1_le_H3 I g ρ a b ha hb s)

/-- An original defining first derivative is bounded by H3. -/
theorem smooth_first_coordinate_le_H3
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J) (i : Fin (Module.finrank ℝ E)) :
    ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (dirs i) (toSection I _ s)‖ ≤
        ‖HermitianSectionH3.smoothEmbeddingH3 I g ρ a b ha hb s‖ :=
  (HermitianSectionH1.graph_coordinate_norm_le I g ρ a b ha hb s (j,some i)).trans
    (smooth_H1_le_H3 I g ρ a b ha hb s)

/-- Every original ordered second derivative is bounded by H3. -/
theorem smooth_second_coordinate_le_H3
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J) (i k : Fin (Module.finrank ℝ E)) :
    ‖HermitianSectionH2.secondDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (dirs i) (dirs k) (toSection I _ s)‖ ≤
        ‖HermitianSectionH3.smoothEmbeddingH3 I g ρ a b ha hb s‖ :=
  (H2JetNorm.smooth_second_coordinate_le_H2 I g ρ a b ha hb s j i k).trans
    (smooth_H2_le_H3 I g ρ a b ha hb s)

/-- Every ordered third derivative is a literal original H3 graph coordinate. -/
theorem thirdJet_coordinate_norm_le_H3
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J) (i k l : Fin (Module.finrank ℝ E)) :
    ‖HermitianSectionH3.thirdDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (dirs i) (dirs k) (dirs l) (toSection I _ s)‖ ≤
      ‖HermitianSectionH3.smoothEmbeddingH3 I g ρ a b ha hb s‖ := by
  change ‖(HermitianSectionH3.graphMap I g ρ a b ha hb s).snd (j,i,k,l)‖ ≤
    ‖HermitianSectionH3.graphMap I g ρ a b ha hb s‖
  exact (PiLp.norm_apply_le _ (j,i,k,l)).trans (WithLp.norm_snd_le _ _)

end IndexTheory.Index.H3JetNorm
