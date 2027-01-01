import Continuation.DiracSmoothH2.H2Core
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Literal donor smooth H2 norm assembly, SpinorSmoothH2Peetre4.lean:8–67,
fixed IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Only obsolete namespace opens and broad producer imports are omitted. -/
noncomputable section
namespace IndexTheory.Index.SmoothH2Assembly

open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology IndexTheory.Index.ComplexSmoothSections
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [SecondCountableTopology F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  Spin4.volumeFinite g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  Spin4.volumeOpenPositive g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))


variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- The genuine minimal H2 graph norm is bounded by its literal OLD H1
component and the unaveraged sum of all ordered second coordinate derivatives. -/
theorem smoothEmbeddingH2_norm_le_H1_add_secondJets
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤
      ‖HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb s‖ +
        ∑ ji : J × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)),
          ‖secondDerivativeL2Linear I (a ji.1) (b ji.1) (ρ ji.1).contMDiff
            (ha ji.1) (hb ji.1) (EuclideanSpace.single ji.2.1 1)
            (EuclideanSpace.single ji.2.2 1) (toSection I _ s)‖ := by
  classical
  have hsq := smoothEmbeddingH2_norm_sq I g ρ a b ha hb s
  have hsum : 0 ≤ ∑ ji, ‖(graphMap I g ρ a b ha hb s).snd ji‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsumsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (fun ji _ => norm_nonneg ((graphMap I g ρ a b ha hb s).snd ji))
  have hN := norm_nonneg (HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb s)
  have hrough : ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤
      ‖HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb s‖ +
      ∑ ji, ‖(graphMap I g ρ a b ha hb s).snd ji‖ := by
    nlinarith [norm_nonneg (smoothEmbeddingH2 I g ρ a b ha hb s),mul_nonneg hN hsum]
  exact hrough
end IndexTheory.Index.SmoothH2Assembly
