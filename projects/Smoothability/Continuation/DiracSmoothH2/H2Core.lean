import Continuation.DiracSecondCoordinate.Donor.SecondCoordinate
import Continuation.SpinCCompatibility.Donor.SpinorL2Space4

/-! Literal original minimal H2 graph carrier and smooth norm-square identity.
Fixed IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252,
HermitianSectionH2.lean:17–26,103–146,190–198. No weak H2 realization is asserted. -/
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

/-- All ordered second partials, with no symmetry quotient and genuine L2 norms. -/
abbrev SecondJetAmbient := PiLp 2
  (fun _ : J × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) =>
    Lp F 2 (volume : Measure EuStd))

/-- The first factor is literally the previously constructed H1. -/
abbrev GraphAmbient := WithLp 2
  (HermitianSectionH1.H1 (F := F) (V := V) I g ρ a b ha hb ×
    SecondJetAmbient (E := E) (F := F) (J := J))

/-- Original smooth sections with their old H1 image and actual second partials. -/
def graphMap : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
    GraphAmbient I g ρ a b ha hb :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    ((HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb).prod
      ((WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp (LinearMap.pi fun j =>
        secondDerivativeL2Linear I (a j.1) (b j.1) (ρ j.1).contMDiff
          (ha j.1) (hb j.1) (EuclideanSpace.single j.2.1 1) (EuclideanSpace.single j.2.2 1))))

def h2Submodule : Submodule ℂ (GraphAmbient (F := F) (V := V) I g ρ a b ha hb) :=
  (graphMap I g ρ a b ha hb).range.topologicalClosure

/-- The minimal second-order graph completion OVER the existing H1. -/
abbrev H2 := h2Submodule I g ρ a b ha hb

def smoothEmbeddingH2 : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
    H2 I g ρ a b ha hb :=
  (graphMap I g ρ a b ha hb).codRestrict _ (fun s =>
    (graphMap I g ρ a b ha hb).range.le_topologicalClosure ⟨s, rfl⟩)

omit [SecondCountableTopology F] in
theorem smoothEmbeddingH2_norm_sq
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ^ 2 =
      ‖HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb s‖ ^ 2 +
        ∑ j, ‖(graphMap I g ρ a b ha hb s).snd j‖ ^ 2 := by
  change ‖graphMap I g ρ a b ha hb s‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  rfl

end FiniteCharts
end IndexTheory.Index.HermitianSectionH2
