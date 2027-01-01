import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeEmpty
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CohomologyVanishing
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.IntegralRelativeEmptyCohomology
open DifferentialGeometry.Topology Set
universe u

/-- Every original relative integral cohomology group of an empty ambient
space is zero, via the pinned original empty-pair comparison. -/
theorem empty_ambient (X : Type u) [TopologicalSpace X] [IsEmpty X] (n : ℕ) (S : Set X) :
    Subsingleton (integralRelativeCohomology n S) := by
  have hS : S = ∅ := by
    ext x
    exact isEmptyElim x
  rw [hS]
  let := integralSingularCohomology_subsingleton_of_isEmpty X n
  exact (integralRelativeToAbsoluteCohomologyEmptyEquiv n X).injective.subsingleton

end IndexTheory.Index.IntegralRelativeEmptyCohomology
#lint- only unusedArguments simpNF checkType synTaut
