import Continuation.SpinCCompatibility.Donor.HermitianSectionL2

/-! The literal original smooth bundle coordinate function. -/
noncomputable section
namespace IndexTheory.Index.HermitianSectionLocalL2
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
open HermitianSectionL2

variable {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [UnitaryAtlas F V]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H M] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [∀ x, Module ℝ (V x)] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  [SecondCountableTopology F]

def coordinates (x₀ : M) (s : SmoothL2 (F := F) (V := V) I μ) (x : M) : F :=
  (trivializationAt F V x₀).linearMapAt ℂ x (toSection I μ s x)

end IndexTheory.Index.HermitianSectionLocalL2
