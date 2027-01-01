import SpinCIndex.evidence.ProHermitianSobolevAliasesConsumer

/-! The original H4 completion is a Banach space. This explicitly named
inherited instance is used by the closed-graph resolvent lift. -/

noncomputable section
open Bundle MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open IndexTheory.Index HermitianSectionL2
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex.ProHermitianH4CompleteConsumer
open ProHermitianSobolevAliasesConsumer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [CompactSpace M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

/-- Completeness is inherited from the original closed H4 graph space. -/
theorem completeH4 [CompleteSpace F] :
    CompleteSpace (SpaceH4 (F := F) (V := V) I g ρ a b ha hb) :=
  HermitianSectionH4.h4Complete (F := F) (V := V) I g ρ a b ha hb

#check @completeH4
#print axioms completeH4

end IndexTheory.SpinCIndex.ProHermitianH4CompleteConsumer
