import Continuation.DiracH3Completion.H3Faithfulness
import Continuation.DiracH1CutoffJets.Analysis.VectorWeakDerivative

/-! The literal ordered third coordinate has its genuine weak-partial meaning. -/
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
/-- Every literal third graph coordinate is the true outer weak partial of
its existing H2 second coordinate. ONE original smooth H3 sequence supplies
both L2 limits. No third-order elliptic regularity or reverse weak realization
is an input to this meaning theorem. -/
theorem thirdJetCoordinate_hasWeakPartialDeriv
    (x : H3 (F := F) (V := V) I g ρ a b ha hb)
    (j : J) (i k l : Fin (Module.finrank ℝ E)) :
    ∀ L : F →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun y => L (thirdJetCoordinate I g ρ a b ha hb j i k l x y))
      (fun y => L (HermitianSectionH2.secondJetCoordinate I g ρ a b ha hb j i k
        (toH2 I g ρ a b ha hb x) y)) Set.univ := by
  have hseq := exists_smooth_sequence (F := F) (V := V) I g ρ a b ha hb x
  obtain ⟨s,hs⟩ := hseq
  have ht : Tendsto (fun n => smoothEmbeddingH3 I g ρ a b ha hb (s n)) atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr hs
  apply VectorWeakDerivative.hasWeakPartialDeriv_of_smooth_tendsto_toLp_volume l
    (fun n => (secondDerivativeCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)).of_le (by
      simp))
    (fun n => HermitianSectionH2.secondDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1))
    (fun n => thirdDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
      (EuclideanSpace.single l 1))
  · have hh := ((HermitianSectionH2.secondJetCoordinate I g ρ a b ha hb j i k).continuous.tendsto
      _).comp
      (((toH2 I g ρ a b ha hb).continuous.tendsto x).comp ht)
    convert hh using 1
    funext n
    rfl
  · have hh := ((thirdJetCoordinate I g ρ a b ha hb j i k l).continuous.tendsto x).comp ht
    convert hh using 1
    funext n
    rfl

end FiniteCharts
end IndexTheory.Index.HermitianSectionH3
