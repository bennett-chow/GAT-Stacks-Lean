import Continuation.DiracSecondCoordinate.Donor.FirstJetLift
import Continuation.DiracSecondCoordinate.Donor.NestedCutoff

/-! Uniform second-coordinate extraction from actual larger-cutoff derivative bounds. -/
noncomputable section
namespace IndexTheory.Index.FirstJetLift
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH2
open ChartTestReconstruction
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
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

omit [SecondCountableTopology F] [∀ (x : M), IsScalarTower ℝ ℂ (V x)] [UnitaryAtlas F V] in
/-- A supplied uniform first-coordinate bound on the original smooth carrier
controls the literal ordered second coordinate of the original first-jet lift. -/
theorem exists_secondCoordinate_bound_of_cutoff_derivative
    (g : SmoothRiemannianMetric I M)
    (N : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) → ℝ)
    (a b : M) (χ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (χ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (χ : M → ℝ) ⊆ (trivializationAt F V b).baseSet)
    (w : EuStd)
    (hbound : ∀ (η : C^∞⟮I, M; ℝ⟯)
      (hηa : tsupport (η : M → ℝ) ⊆ (chartAt H a).source)
      (hηb : tsupport (η : M → ℝ) ⊆ (trivializationAt F V b).baseSet),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ,
        ‖HermitianSectionH1.derivativeL2Linear I a b η.contMDiff hηa hηb w
          (toSection I _ ψ)‖ ≤ K * N ψ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ, ∀ v : EuStd,
      ‖secondDerivativeL2Linear I a b χ.contMDiff ha hb v w (toSection I _ ψ)‖ ≤
        K * N (firstJetLift I g a b χ.contMDiff ha hb ψ v) := by
  obtain ⟨η, hη, hηa, hηb, he, _⟩ :=
    NestedChartCutoff.exists_nested_chart_cutoff (F := F) (V := V) I a b χ ha hb
  obtain ⟨K, hK, hKbound⟩ := hbound ⟨η, hη⟩ hηa hηb
  refine ⟨K, hK, ?_⟩
  intro ψ v
  have hid := firstJetLift_derivativeL2 I g a b χ.contMDiff ha hb
    hη hηa hηb he.self_of_nhdsSet ψ v w
  exact (congrArg norm hid).symm.le.trans
    (hKbound (firstJetLift I g a b χ.contMDiff ha hb ψ v))
end IndexTheory.Index.FirstJetLift
