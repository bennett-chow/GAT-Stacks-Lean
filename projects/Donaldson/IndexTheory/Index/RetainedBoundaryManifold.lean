import IndexTheory.Index.RetainedSmoothBoundaryModel
import DifferentialGeometry.Geometry.Boundary.Manifold.Basic
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RetainedBoundaryManifold
open Set Topology
open scoped Manifold ContDiff
open FixedBoundaryModel RetainedHalfspaceModel
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
variable (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X]
  (M : Type*) [TopologicalSpace M] [ChartedSpace (Halfspace X) M]
  [IsManifold (model X) ∞ M]

/-- The induced charts are on the literal native boundary subtype. They use
the tangential coordinate of the retained atlas and the PC/GC construction. -/
@[instance_reducible] def chartedSpace : ChartedSpace X ((model X).boundary M) :=
  BoundaryManifold.chartedSpace (I:=model X) (M:=M)

theorem isManifold :
    let := chartedSpace X M
    IsManifold 𝓘(ℝ,X) ∞ ((model X).boundary M) := by
  exact BoundaryManifold.isManifold (I:=model X) (M:=M)

omit [FiniteDimensional ℝ X] in
/-- Compactness uses the actual closed native boundary, including all its
components. No chosen local link or proper subset stands in for it. -/
theorem compact [CompactSpace M] : CompactSpace ((model X).boundary M) :=
  isCompact_iff_compactSpace.mp
    ((model X).isClosed_boundary (n:=∞) (by simp)).isCompact

omit [FiniteDimensional ℝ X] [IsManifold (model X) ∞ M] in
theorem t2 [T2Space M] : T2Space ((model X).boundary M) := inferInstance

omit [FiniteDimensional ℝ X] [IsManifold (model X) ∞ M] in
theorem secondCountable [SecondCountableTopology M] :
    SecondCountableTopology ((model X).boundary M) := inferInstance

omit [FiniteDimensional ℝ X] in
/-- The ambient boundary inclusion is closed; its induced topology is the
original subspace topology throughout. -/
theorem closed_inclusion :
    IsClosedEmbedding ((↑) : ((model X).boundary M) → M) :=
  ((model X).isClosed_boundary (n:=∞) (by simp)).isClosedEmbedding_subtypeVal

end IndexTheory.Index.RetainedBoundaryManifold
#lint- only unusedArguments simpNF synTaut
