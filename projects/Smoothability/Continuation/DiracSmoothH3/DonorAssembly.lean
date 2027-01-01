import Continuation.DiracSecondCoordinate.Donor.FirstJetLift
import Continuation.DiracH3Completion.H3Projections
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Original third-jet recovery and original H3 norm assembly from
IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252, SmoothH3Assembly.
Imports, obsolete opens, volume APIs and whitespace are adapted; norm arithmetic is
factored through a private real inequality while preserving the original H3 norm.
No resource or transparency override is retained. -/
noncomputable section
namespace IndexTheory.Index.SmoothH3Assembly

open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH2 HermitianSectionH3
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology IndexTheory.Index.ComplexSmoothSections
private theorem le_add_sum_of_sq {K : Type*} [Fintype K]
    {a b : ℝ} {f : K → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : ∀ k, 0 ≤ f k)
    (hsq : a ^ 2 = b ^ 2 + ∑ k, (f k) ^ 2) : a ≤ b + ∑ k, f k := by
  classical
  have hsum : 0 ≤ ∑ k, f k := Finset.sum_nonneg fun k _ => hf k
  have hsumsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun k _ => hf k)
  apply (sq_le_sq₀ ha (add_nonneg hb hsum)).mp
  rw [hsq]
  nlinarith only [hsumsq, mul_nonneg hb hsum]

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


omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] [UnitaryAtlas F V] in
/-- Exact ordered third-jet recovery from the actual first-jet lift. -/
theorem firstJetLift_secondDerivativeL2 (g : SmoothRiemannianMetric I M) (a b : M) {χ η : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet)
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ (trivializationAt F V b).baseSet)
    (hηone : ∀ x ∈ tsupport χ, η x = 1)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) (v w t : EuStd) :
    secondDerivativeL2Linear I a b hη hηa hηb w t
      (toSection I _ (FirstJetLift.firstJetLift I g a b hχ ha hb s v)) =
        thirdDerivativeL2Linear I a b hχ ha hb v w t (toSection I _ s) := by
  apply Lp.ext
  filter_upwards [(secondDerivativeCoordinates_memLp I a b hη hηa hηb
      (toSection I _ (FirstJetLift.firstJetLift I g a b hχ ha hb s v)) w t).coeFn_toLp,
    (thirdDerivativeCoordinates_memLp I a b hχ ha hb
      (toSection I _ s) v w t).coeFn_toLp] with y hy hz
  simp only [secondDerivativeL2Linear, thirdDerivativeL2Linear,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [hy, hz,FirstJetLift.firstJetLift_coordinates I g a b hχ ha hb s v η hηone]


variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- The genuine minimal H3 graph norm is bounded by its literal OLD H2
component and the unaveraged sum of all ordered third coordinate derivatives. -/
theorem smoothEmbeddingH3_norm_le_H2_add_thirdJets
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH3 I g ρ a b ha hb s‖ ≤
      ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ +
        ∑ ji : J × (Fin (Module.finrank ℝ E) ×
            (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))),
          ‖thirdDerivativeL2Linear I (a ji.1) (b ji.1) (ρ ji.1).contMDiff
            (ha ji.1) (hb ji.1) (EuclideanSpace.single ji.2.1 1)
            (EuclideanSpace.single ji.2.2.1 1) (EuclideanSpace.single ji.2.2.2 1)
            (toSection I _ s)‖ := by
  exact le_add_sum_of_sq
    (norm_nonneg (smoothEmbeddingH3 I g ρ a b ha hb s))
    (norm_nonneg (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s))
    (fun ji => norm_nonneg ((HermitianSectionH3.graphMap I g ρ a b ha hb s).snd ji))
    (HermitianSectionH3.smoothEmbeddingH3_norm_sq I g ρ a b ha hb s)
end IndexTheory.Index.SmoothH3Assembly
