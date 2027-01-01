import Continuation.DiracH3Upper.H3JetNorm
import Continuation.DiracH3Upper.UniformExpression

/-! Original Hermitian defining expressions are estimated before native specialization. -/
noncomputable section
namespace IndexTheory.Index.H3JetNorm
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal IndexTheory.Index.ComplexSmoothSections
local notation "P₀" => IndexTheory.Index.FirstOrderGraphMollification.firstOrder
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



/-- One defining cutoff gives a uniform second-output estimate from the literal H3 norm. -/
theorem exists_defining_second_output_bound {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (j : J)
    (ac : Fin (Module.finrank ℝ E) → EuStd → F →L[ℝ] W) (bc : EuStd → F →L[ℝ] W)
    (hac : ∀ i, ContDiff ℝ ∞ (ac i)) (hacc : ∀ i, HasCompactSupport (ac i))
    (hbc : ContDiff ℝ ∞ bc) (hbcc : HasCompactSupport bc) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      ∀ i k, (eLpNorm (fun y => fderiv ℝ (fun z => fderiv ℝ
        (P₀ ac bc dirs (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ ψ)))
        z (dirs i)) y (dirs k)) 2 volume).toReal ≤
        B * ‖HermitianSectionH3.smoothEmbeddingH3 I g ρ a b ha hb ψ‖ := by
  exact EuclideanH3Upper.exists_firstOrder_second_toReal_bound ac bc hac hacc hbc hbcc
    (fun ψ => chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ ψ))
    (fun ψ => chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (toSection I _ ψ))
    (fun ψ => chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (toSection I _ ψ))
    (fun ψ i => chartCoordinates_fderiv_memLp I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (toSection I _ ψ) (dirs i))
    (fun ψ i k => HermitianSectionH2.secondDerivativeCoordinates_memLp
      I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I _ ψ) (dirs i) (dirs k))
    (fun ψ i k l => HermitianSectionH3.thirdDerivativeCoordinates_memLp
      I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I _ ψ)
      (dirs i) (dirs k) (dirs l))
    (fun ψ => ‖HermitianSectionH3.smoothEmbeddingH3
      (F := F) (V := V) I g ρ a b ha hb ψ‖) (fun _ => norm_nonneg _)
    (fun ψ => smooth_value_coordinate_le_H3 I g ρ a b ha hb ψ j)
    (fun ψ i => smooth_first_coordinate_le_H3 I g ρ a b ha hb ψ j i)
    (fun ψ i k => smooth_second_coordinate_le_H3 I g ρ a b ha hb ψ j i k)
    (fun ψ i k l => thirdJet_coordinate_norm_le_H3 I g ρ a b ha hb ψ j i k l)

end IndexTheory.Index.H3JetNorm
