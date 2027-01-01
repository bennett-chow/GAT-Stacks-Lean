import Continuation.DiracH2Resolvent.ClosedGraphLift
import Continuation.DiracH3Operator.HermitianExtension

/-! Closed-graph bounded lifting into the unchanged original Hermitian H3,
with the original normed-space and completeness witnesses supplied explicitly. -/
noncomputable section
namespace IndexTheory.Index.HermitianSectionH3
open Bundle MeasureTheory Set
open HermitianSectionL2 HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology IndexTheory.Index.ComplexSmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]

section FiniteCharts
variable [T2Space M] [UnitaryAtlas F V] [SecondCountableTopology F]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) := Spin4.volumeFinite g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := Spin4.volumeOpenPositive g
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

omit [SecondCountableTopology F] in
/-- Pointwise original-H3 range and faithful original L2 inclusion give the
unique bounded lift. No closed range or supplied lift bound is assumed. -/
theorem existsUnique_bounded_lift_of_range [CompleteSpace F]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (hJ : Function.Injective (inclusion (F := F) (V := V) I g ρ a b ha hb))
    (B : X →L[ℂ] L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (hrange : ∀ x, ∃ z : H3 (F := F) (V := V) I g ρ a b ha hb,
      inclusion I g ρ a b ha hb z = B x) :
    ∃! Q : X →L[ℂ] H3 (F := F) (V := V) I g ρ a b ha hb,
      (inclusion I g ρ a b ha hb).comp Q = B :=
  Smoothability.DiracH2Resolvent.existsUnique_continuous_lift_of_range
    (𝕜 := ℂ) (X := X) (Z := H3 (F := F) (V := V) I g ρ a b ha hb)
    (nsZ := originalNormedSpace (F := F) (V := V) I g ρ a b ha hb)
    (cZ := h3Complete (F := F) (V := V) I g ρ a b ha hb)
    (inclusion (F := F) (V := V) I g ρ a b ha hb) hJ B hrange

end FiniteCharts
end IndexTheory.Index.HermitianSectionH3
